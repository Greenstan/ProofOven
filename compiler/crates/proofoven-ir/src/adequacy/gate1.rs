use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Spanned, TopDecl};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_expr_idents;
use crate::types::ProtoItem;

// ---------------------------------------------------------------------------
// Gate 1: E_ADEQ_STATEFUL_COLLAPSE
// ---------------------------------------------------------------------------

pub(super) fn gate1_stateful_collapse(
    decls: &[&Spanned<TopDecl>],
    proto_map: &BTreeMap<&str, &ProtoItem>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let (name, headers) = match &decl.node {
            TopDecl::Theorem { name, headers, .. }
            | TopDecl::Lemma { name, headers, .. } => (name, headers),
            _ => continue,
        };

        let Some(claim) = &headers.claim else {
            continue;
        };

        // Reactive UC-style `realizes` / indifferentiability `indiff` claims are NOT a single-round stateless collapse.
        if matches!(claim.node, Expr::Realizes { .. } | Expr::Indiff { .. }) {
            continue;
        }

        let mut claim_idents = BTreeSet::new();
        collect_expr_idents(&claim.node, &mut claim_idents);

        for ident in claim_idents {
            if let Some(proto) = proto_map.get(ident.as_str()) {
                if proto.stateful {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_STATEFUL_COLLAPSE",
                            OvenVerdict::Underbaked,
                            claim.span,
                            format!(
                                "theorem '{name}' claims a single-round stateless game on stateful multi-round protocol '{}' (rounds: {})",
                                proto.name, proto.rounds_expr
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Model '{}' as a reactive 'realizes <Functionality>' claim with a stateful simulator.",
                            proto.name
                        )),
                    );
                    break;
                }
            }
        }
    }
}
