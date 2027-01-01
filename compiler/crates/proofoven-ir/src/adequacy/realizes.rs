use std::collections::BTreeSet;

use proofoven_syntax::{Expr, Spanned, TopDecl};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::expr_head_name;

// ---------------------------------------------------------------------------
// PRO-05: E_ADEQ_UNKNOWN_REALIZES (`realizes` target must be a declared functionality)
// ---------------------------------------------------------------------------

pub(super) fn check_realizes_targets(
    decls: &[&Spanned<TopDecl>],
    imported_names: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut declared_funcs: BTreeSet<&str> = BTreeSet::new();
    for decl in decls {
        if let TopDecl::Functionality { name, .. } = &decl.node {
            declared_funcs.insert(name.as_str());
        }
    }

    for decl in decls {
        match &decl.node {
            TopDecl::Protocol {
                name,
                realizes: Some(target_expr),
                ..
            } => {
                if let Some(f_name) = expr_head_name(&target_expr.node) {
                    if !f_name.is_empty()
                        && !declared_funcs.contains(f_name)
                        && !imported_names.contains(f_name)
                    {
                        let mut d = DiagnosticEnvelope::error(
                            "E_ADEQ_UNKNOWN_REALIZES",
                            OvenVerdict::Underbaked,
                            target_expr.span,
                            format!(
                                "protocol '{name}' declares `realizes {f_name}`, but '{f_name}' is not a declared `functionality` in scope"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Declare `functionality {f_name}:` in scope or correct the realized functionality name."
                        ));
                        if !declared_funcs.is_empty() {
                            let avail: Vec<&str> = declared_funcs.iter().copied().collect();
                            d = d.with_repair(format!(
                                "Declared functionalities in scope: [{}].",
                                avail.join(", ")
                            ));
                        }
                        diags.push(d);
                    }
                }
            }
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let kind = if matches!(decl.node, TopDecl::Theorem { .. }) {
                    "theorem"
                } else {
                    "lemma"
                };
                if let Some(claim) = &headers.claim {
                    if let Expr::Realizes { func, .. } = &claim.node {
                        if let Some(f_name) = expr_head_name(&func.node) {
                            if !f_name.is_empty()
                                && !declared_funcs.contains(f_name)
                                && !imported_names.contains(f_name)
                            {
                                let mut d = DiagnosticEnvelope::error(
                                    "E_ADEQ_UNKNOWN_REALIZES",
                                    OvenVerdict::Underbaked,
                                    func.span,
                                    format!(
                                        "{kind} '{name}' claims realization of '{f_name}', which is not a declared `functionality` in scope"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Declare `functionality {f_name}:` in scope or correct the functionality name."
                                ));
                                if !declared_funcs.is_empty() {
                                    let avail: Vec<&str> =
                                        declared_funcs.iter().copied().collect();
                                    d = d.with_repair(format!(
                                        "Declared functionalities in scope: [{}].",
                                        avail.join(", ")
                                    ));
                                }
                                diags.push(d);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
