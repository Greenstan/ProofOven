use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, HopStrategy, ProofItem, Span, Spanned};

use crate::assumptions::{canonical_assumption_name, parse_assumption_parts};
use crate::lower::{collect_expr_idents, format_expr};

pub(super) fn collect_assumption_atoms(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Binary {
            op: BinOp::BitOr | BinOp::Or,
            lhs,
            rhs,
        } => {
            collect_assumption_atoms(&lhs.node, out);
            collect_assumption_atoms(&rhs.node, out);
        }
        _ => out.push(format_expr(expr)),
    }
}

fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if !(t.starts_with('(') && t.ends_with(')')) {
            return t;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

pub(super) fn split_assumption_disjunction_text(raw: &str) -> Vec<String> {
    let inner = strip_outer_parens(raw);
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '|' if depth == 0 => {
                let piece = strip_outer_parens(&inner[start..idx]).trim();
                if !piece.is_empty() {
                    parts.push(piece.to_string());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = strip_outer_parens(&inner[start..]).trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    parts
}

/// Structural assumption matching (Gate 4, `AUD-IR-02` / `DS:EXT-GW5-205`):
/// compares normalized base tail AND exact normalized argument list so
/// `DDH(G) != DDH(H)` and `PRF(AES256) != PRF(DES)`.
pub(super) fn assump_matches(declared: &str, used: &str) -> bool {
    let d_clean = strip_outer_parens(declared);
    let u_clean = strip_outer_parens(used);
    if canonical_assumption_name(d_clean) == canonical_assumption_name(u_clean) {
        return true;
    }
    let (d_base, d_args) = parse_assumption_parts(d_clean);
    let (u_base, u_args) = parse_assumption_parts(u_clean);
    let bases_match = if d_base.contains('.') && u_base.contains('.') {
        canonical_assumption_name(&d_base) == canonical_assumption_name(&u_base)
    } else {
        let d_tail = d_base.rsplit('.').next().unwrap_or(d_base.as_str());
        let u_tail = u_base.rsplit('.').next().unwrap_or(u_base.as_str());
        d_tail == u_tail
    };
    if !bases_match || d_args.len() != u_args.len() {
        return false;
    }
    d_args
        .iter()
        .zip(u_args.iter())
        .all(|(da, ua)| canonical_assumption_name(da) == canonical_assumption_name(ua))
}

pub(super) fn collect_proof_assump_usage(
    proof: &[Spanned<ProofItem>],
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                collect_proof_assump_usage(body, lemma_assumps, reduced, consumed);
            }
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    record_strategy_usage(&h.strategy, item.span, lemma_assumps, reduced, consumed);
                    if let Some(loss) = &h.loss {
                        collect_expr_idents(&loss.node, consumed);
                        collect_loss_assump_atoms(&loss.node, consumed);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                record_strategy_usage(strat, item.span, lemma_assumps, reduced, consumed);
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
}

fn collect_loss_assump_atoms(expr: &Expr, consumed: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if matches!(&callee.node, Expr::Ident(n) if n == "Adv") {
                let mut atoms = Vec::new();
                for a in args {
                    collect_assumption_atoms(&a.value.node, &mut atoms);
                }
                consumed.extend(atoms);
            } else {
                for a in args {
                    collect_loss_assump_atoms(&a.value.node, consumed);
                }
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_loss_assump_atoms(&lhs.node, consumed);
            collect_loss_assump_atoms(&rhs.node, consumed);
        }
        Expr::Unary { expr: inner, .. } => collect_loss_assump_atoms(&inner.node, consumed),
        _ => {}
    }
}

fn record_strategy_usage(
    strat: &HopStrategy,
    span: Span,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    if strat.kind == "reduce" {
        let atoms = if !strat.detail.is_empty() {
            split_assumption_disjunction_text(&strat.detail)
        } else if let Some(first) = strat.args.first() {
            let mut out = Vec::new();
            collect_assumption_atoms(&first.node, &mut out);
            out
        } else {
            Vec::new()
        };
        for atom in atoms {
            if !atom.is_empty() {
                consumed.insert(atom.clone());
                reduced.push((atom, span));
            }
        }
    }
    if !strat.detail.is_empty() {
        for atom in split_assumption_disjunction_text(&strat.detail) {
            if let Some(assumps) = lemma_assumps.get(atom.trim()) {
                for a in assumps {
                    consumed.insert(a.clone());
                }
            }
        }
    }
    for a in &strat.args {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&a.node, &mut idents);
        for id in idents {
            if let Some(assumps) = lemma_assumps.get(&id) {
                for la in assumps {
                    consumed.insert(la.clone());
                }
            }
            consumed.insert(id);
        }
    }
}
