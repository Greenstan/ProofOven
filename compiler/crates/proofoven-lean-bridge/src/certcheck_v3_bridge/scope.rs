//! AST declaration scoping, `refine` resolution, and L3 / no-`admit` guards.

use proofoven_ir::TypedIr;
use proofoven_prover::TheoremProofReport;
use proofoven_syntax::{Param, Spanned, Stmt, TopDecl};

#[derive(Clone, Copy)]
pub(super) struct FnDeclRef<'a> {
    pub(super) params: &'a [Param],
    pub(super) body: &'a [Spanned<Stmt>],
}

#[derive(Default)]
pub(super) struct ReductionCostCounters {
    pub(super) choose_calls: usize,
    pub(super) guess_calls: usize,
    pub(super) group_muls: usize,
    pub(super) group_pows: usize,
    pub(super) group_invs: usize,
}

impl ReductionCostCounters {
    pub(super) fn format_summary(&self, reduction_name: &str, adv_name: &str) -> String {
        let mut ops = Vec::new();
        if self.group_muls > 0 {
            ops.push(format!("+{} group mul", self.group_muls));
        }
        if self.group_pows > 0 {
            ops.push(format!("+{} group pow", self.group_pows));
        }
        if self.group_invs > 0 {
            ops.push(format!("+{} group inv", self.group_invs));
        }
        let ops_suffix = if ops.is_empty() {
            String::new()
        } else {
            format!(", {}", ops.join(", "))
        };
        if self.choose_calls == 1 && self.guess_calls == 1 {
            format!(
                "{reduction_name} calls {adv_name} once (1 choose + 1 guess{ops_suffix})"
            )
        } else {
            format!(
                "{reduction_name} calls {adv_name} ({} choose + {} guess{ops_suffix})",
                self.choose_calls, self.guess_calls
            )
        }
    }
}

fn flatten_non_module_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        if matches!(item.node, TopDecl::Module { .. }) {
            continue;
        }
        out.push(item);
        match &item.node {
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => flatten_non_module_decls(body, out),
            TopDecl::Assumption { games, .. } => flatten_non_module_decls(games, out),
            _ => {}
        }
    }
}

fn module_contains_theorem(items: &[Spanned<TopDecl>], theorem_name: &str) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Theorem { name, .. } => name == theorem_name,
        TopDecl::Module { body, .. } => module_contains_theorem(body, theorem_name),
        _ => false,
    })
}

/// R3-BRG-01 / AUD-PRV-6: Collect declarations strictly visible to `theorem_name`
/// (its enclosing module body first, followed by top-level non-module declarations).
/// Sibling modules are NEVER included, eliminating cross-module unqualified shadowing.
pub(crate) fn collect_theorem_scope_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    theorem_name: &str,
) -> Vec<&'a Spanned<TopDecl>> {
    fn find_enclosing<'a>(
        items: &'a [Spanned<TopDecl>],
        theorem_name: &str,
    ) -> Option<&'a [Spanned<TopDecl>]> {
        for item in items {
            if let TopDecl::Module { body, .. } = &item.node {
                if let Some(inner) = find_enclosing(body, theorem_name) {
                    return Some(inner);
                }
                if module_contains_theorem(body, theorem_name) {
                    return Some(body.as_slice());
                }
            }
        }
        None
    }

    let mut out = Vec::new();
    if let Some(mod_body) = find_enclosing(items, theorem_name) {
        flatten_non_module_decls(mod_body, &mut out);
    }
    flatten_non_module_decls(items, &mut out);
    out
}

/// R5-PRV-03: Resolve `refine` statements for `theorem_name`, failing closed if BOTH
/// an external `refine <thm>:` and an inline `theorem ... refine:` block exist (or
/// if multiple external `refine` blocks target the same theorem).
pub(crate) fn find_refine_stmts_checked<'a>(
    decls: &[&'a Spanned<TopDecl>],
    theorem_name: &str,
) -> Result<Option<&'a [Spanned<Stmt>]>, String> {
    let mut external: Vec<&'a [Spanned<Stmt>]> = Vec::new();
    let mut inline: Option<&'a [Spanned<Stmt>]> = None;

    for d in decls {
        match &d.node {
            TopDecl::Refine { target, body } if target == theorem_name => {
                // Deduplicate identical pointer slices (when top-level + module overlap)
                let ptr = body.as_ptr();
                if !external.iter().any(|s| s.as_ptr() == ptr) {
                    external.push(body.as_slice());
                }
            }
            TopDecl::Theorem { name, refine, .. }
                if name == theorem_name && !refine.is_empty() =>
            {
                inline = Some(refine.as_slice());
            }
            _ => {}
        }
    }

    if external.len() > 1 {
        return Err(format!(
            "duplicate external `refine` blocks for theorem `{theorem_name}`"
        ));
    }
    if !external.is_empty() && inline.is_some() {
        return Err(format!(
            "conflicting external `refine {theorem_name}:` and inline `theorem {theorem_name} ... refine:` blocks (split-brain forbidden)"
        ));
    }
    Ok(external.into_iter().next().or(inline))
}

fn proof_items_contain_admit(items: &[Spanned<proofoven_syntax::ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            proofoven_syntax::ProofItem::ByStrategy(strat) => {
                if strat.kind.eq_ignore_ascii_case("admit") {
                    return true;
                }
            }
            proofoven_syntax::ProofItem::HopChain { hops, .. } => {
                if hops
                    .iter()
                    .any(|hop| hop.strategy.kind.eq_ignore_ascii_case("admit"))
                {
                    return true;
                }
            }
            proofoven_syntax::ProofItem::Case { body, .. } => {
                if proof_items_contain_admit(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// AUD-CRT-1: Reject V3 semantic certification whenever the source is below L3 or the
/// theorem contains any open `by admit(...)`.
pub(crate) fn check_v3_theorem_l3_no_admit(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    thm_report: &TheoremProofReport,
) -> Result<(), String> {
    if ir.level != proofoven_syntax::Level::L3 {
        return Err(format!(
            "V3 semantic certification requires `level L3`, found `{:?}`",
            ir.level
        ));
    }
    for d in decls {
        if let TopDecl::Theorem { name, proof, .. } = &d.node {
            if name == &thm_report.theorem_name && proof_items_contain_admit(proof) {
                return Err(format!(
                    "theorem `{}` proof contains `by admit(...)` (forbidden at L3)",
                    thm_report.theorem_name
                ));
            }
        }
    }
    Ok(())
}
