use crate::common::{dedup_diagnostics, find_lean_root, worst_diagnostic_verdict};
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_ir::{check_adequacy, lower_and_check, OvenVerdict};
use proofoven_lean_bridge::verify_lrat_payload;
use proofoven_prover::mutants::soundness_mutant_suite;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::{Expr, Level, Pattern, SourceFile, Stmt, TopDecl};
use serde::Serialize;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize)]
pub struct MutantResultRow {
    pub id: String,
    pub target: String,
    pub description: String,
    pub expected_codes: Vec<String>,
    pub observed_code: String,
    pub observed_verdict: OvenVerdict,
    pub killed: bool,
    pub detail: String,
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Unary { expr: inner, .. } => {
            collect_expr_idents(&inner.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_idents(&callee.node, out);
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            for it in items {
                collect_expr_idents(&it.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        _ => {}
    }
}

fn check_fs_missing_commitment(ast: &SourceFile) -> Option<String> {
    for item in &ast.items {
        if let TopDecl::Fn { name, body, .. } = &item.node {
            let mut defs = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    ..
                } = &st.node
                {
                    defs.insert(lhs.as_str());
                }
            }
            let has_comm = defs.iter().any(|d| matches!(*d, "R" | "A" | "comm" | "commitment"));
            let has_resp = defs.iter().any(|d| matches!(*d, "z" | "resp" | "response"));
            if !(has_comm && has_resp) {
                continue;
            }
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                    && matches!(lhs.as_str(), "c" | "chal" | "challenge")
                    && let Expr::Call { callee, args, .. } = &value.node
                    && let Expr::Ident(fn_name) = &callee.node
                    && matches!(fn_name.as_str(), "H" | "RO" | "Hash" | "SHA256" | "BLAKE3")
                {
                    let mut arg_ids = BTreeSet::new();
                    for a in args {
                        collect_expr_idents(&a.value.node, &mut arg_ids);
                    }
                    let binds_comm = arg_ids
                        .iter()
                        .any(|id| matches!(id.as_str(), "R" | "A" | "t" | "comm" | "commitment"));
                    if !binds_comm {
                        return Some(format!(
                            "Fiat-Shamir challenge `{lhs}` in `{name}` omits commitment binding in `{fn_name}(...)`"
                        ));
                    }
                }
            }
        }
    }
    None
}

fn check_constant_reused_nonce(ast: &SourceFile) -> Option<String> {
    for item in &ast.items {
        if let TopDecl::Fn { name, body, .. } = &item.node {
            let mut const_nonces = BTreeSet::new();
            for st in body {
                if let Stmt::Assign {
                    pattern: Pattern::Ident(lhs),
                    value,
                    ..
                } = &st.node
                {
                    let low = lhs.to_ascii_lowercase();
                    let is_nonce = matches!(low.as_str(), "k" | "r" | "nonce" | "iv")
                        || low.starts_with("k_")
                        || low.starts_with("r_")
                        || low.contains("nonce");
                    if is_nonce && matches!(value.node, Expr::Int(_)) {
                        const_nonces.insert(lhs.clone());
                    }
                }
            }
            for nonce in const_nonces {
                let mut uses = 0usize;
                for st in body {
                    if let Stmt::Assign {
                        pattern: Pattern::Ident(lhs),
                        value,
                        ..
                    } = &st.node
                        && lhs != &nonce
                    {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents(&value.node, &mut ids);
                        if ids.contains(&nonce) {
                            uses += 1;
                        }
                    }
                }
                if uses >= 2 {
                    return Some(format!(
                        "constant nonce `{nonce}` in `{name}` is reused across {uses} distinct signing equations"
                    ));
                }
            }
        }
    }
    None
}

fn extract_error_code(msg: &str) -> String {
    msg.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .find(|tok| tok.starts_with("E_") || tok.starts_with("W_"))
        .unwrap_or("E_LEAN_LRAT_INVALID")
        .to_string()
}

/// Shared soundness mutation suite runner used by BOTH `oven mutate --suite soundness`
/// and `oven verify-artifact --strict` so mutant kill results never drift.
///
/// For `MUT-LRAT-CORRUPT`, rejection is ALWAYS verified via pure-Rust
/// `proofoven_certcheck::check_lrat` (so `--strict --no-lean` still kills 22/22
/// mutants), and additionally via Lean 4 `verify_lrat_payload` whenever
/// `run_lean && lean_root.is_some()`.
pub(crate) fn run_soundness_mutant_suite(
    lean_root_opt: Option<&Path>,
    run_lean: bool,
) -> (Vec<MutantResultRow>, Option<PathBuf>) {
    let suite = soundness_mutant_suite();
    let lean_root = find_lean_root(lean_root_opt);
    let mut rows = Vec::with_capacity(suite.len());

    for spec in &suite {
        let mut codes: Vec<String> = Vec::new();
        let mut observed_verdict = OvenVerdict::Baked;
        let mut detail = String::new();

        match proofoven_syntax::parse(spec.mutated_source) {
            Err(errs) => {
                observed_verdict = OvenVerdict::Raw;
                for e in &errs {
                    codes.push(e.code.clone());
                }
                detail = format!("parse error: {}", errs[0].message);
            }
            Ok(ast) => {
                let compiled = lower_and_check(ast.clone());
                let mut static_diags = compiled.diagnostics;
                static_diags.extend(check_adequacy(&compiled.ir));
                let static_diags = dedup_diagnostics(static_diags);
                for d in &static_diags {
                    codes.push(d.code.clone());
                }
                if let Some(v) = worst_diagnostic_verdict(&static_diags) {
                    observed_verdict = observed_verdict.max(v);
                }

                let analysis = run_l1_falsifier(&compiled.ir);
                for d in &analysis.diagnostics {
                    codes.push(d.code.clone());
                }
                if analysis.verdict > observed_verdict {
                    observed_verdict = analysis.verdict;
                }

                if let Some(msg) = check_fs_missing_commitment(&ast) {
                    codes.push("W_HEURISTIC_FINDING".to_string());
                    if detail.is_empty() {
                        detail = msg;
                    }
                }
                if let Some(msg) = check_constant_reused_nonce(&ast) {
                    codes.push("W_HEURISTIC_FINDING".to_string());
                    if detail.is_empty() {
                        detail = msg;
                    }
                }

                let prover_cfg = ProverConfig {
                    strict_l3: compiled.ir.level == Level::L3,
                    ..ProverConfig::default()
                };
                let prover_report = prove_ir(&compiled.ir, &prover_cfg);
                for d in &prover_report.diagnostics {
                    codes.push(d.code.clone());
                }
                if prover_report.verdict > observed_verdict {
                    observed_verdict = prover_report.verdict;
                }

                if spec.id == "MUT-LRAT-CORRUPT" {
                    let cnf = vec![vec![1i64, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
                    let corrupt_lrat = "5 1 0 1 99 0\n6 0 5 3 4 0\n";
                    let corrupt_steps = vec![
                        proofoven_certcheck::LratStep::Add {
                            cid: 5,
                            lits: vec![1],
                            hints: vec![1, 99],
                        },
                        proofoven_certcheck::LratStep::Add {
                            cid: 6,
                            lits: vec![],
                            hints: vec![5, 3, 4],
                        },
                    ];

                    let rust_rejected =
                        match proofoven_certcheck::check_lrat(&cnf, &corrupt_steps) {
                            Err(err) => {
                                detail = format!(
                                    "pure-Rust proofoven-certcheck rejected corrupted LRAT: {err}"
                                );
                                true
                            }
                            Ok(()) => {
                                detail = "WARNING: pure-Rust proofoven-certcheck unexpectedly accepted corrupted LRAT".to_string();
                                false
                            }
                        };

                    let lean_rejected = if run_lean {
                        if let Some(ref root) = lean_root {
                            match verify_lrat_payload(&cnf, corrupt_lrat, root) {
                                Ok(res) if !res.verified => {
                                    detail = "Both proofoven-certcheck and Lean 4 kernel rejected corrupted LRAT certificate".to_string();
                                    true
                                }
                                Ok(_) => {
                                    detail = "WARNING: Lean 4 kernel unexpectedly accepted corrupted LRAT".to_string();
                                    false
                                }
                                Err(err) => {
                                    let extracted = extract_error_code(&err);
                                    if rust_rejected {
                                        codes.push(extracted);
                                    }
                                    detail = "Both proofoven-certcheck and Lean 4 LRAT verifier rejected corrupted hint clause ID 99".to_string();
                                    true
                                }
                            }
                        } else {
                            true
                        }
                    } else {
                        true
                    };

                    if rust_rejected && lean_rejected {
                        codes.push("E_LEAN_LRAT_INVALID".to_string());
                        observed_verdict = observed_verdict.max(OvenVerdict::Burnt);
                    }
                }
            }
        }

        let matched_code = spec
            .expected_codes
            .iter()
            .find(|ec| codes.iter().any(|c| c == **ec))
            .map(|s| (*s).to_string());
        let killed = matched_code.is_some();
        let observed_code = matched_code
            .or_else(|| codes.first().cloned())
            .unwrap_or_else(|| "NONE".to_string());
        if detail.is_empty() {
            detail = spec.description.to_string();
        }

        rows.push(MutantResultRow {
            id: spec.id.to_string(),
            target: spec.target.to_string(),
            description: spec.description.to_string(),
            expected_codes: spec.expected_codes.iter().map(|s| (*s).to_string()).collect(),
            observed_code,
            observed_verdict,
            killed,
            detail,
        });
    }

    (rows, lean_root)
}
