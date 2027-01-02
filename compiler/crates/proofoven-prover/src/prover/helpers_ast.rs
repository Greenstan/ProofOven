use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, LambdaBody, Pattern, Span, Stmt};

use crate::bound_algebra::format_expr_compact;

pub(super) fn real_protocol_name(game_ref: &str) -> Option<String> {
    let t = game_ref.trim();
    let inner = t
        .strip_prefix("Real(")
        .and_then(|r| r.strip_suffix(')'))
        .unwrap_or(t)
        .trim();
    // Only treat protocol-style references (not local game identifiers with generic names).
    if inner.is_empty() || inner == "Real" || inner == "Start" || inner == "Goal" {
        return None;
    }
    Some(inner.split('(').next().unwrap_or(inner).trim().to_string())
}

pub(super) fn collect_value_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::Field { base: expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => collect_value_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_value_idents(&lhs.node, out);
            collect_value_idents(&rhs.node, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_value_idents(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_value_idents(&base.node, out);
            collect_value_idents(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_value_idents(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_value_idents(&cond.node, out);
            collect_value_idents(&then_expr.node, out);
            collect_value_idents(&else_expr.node, out);
        }
        Expr::Range { start, end, .. } => {
            collect_value_idents(&start.node, out);
            collect_value_idents(&end.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_value_idents(&proto.node, out);
            collect_value_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_value_idents(&construction.node, out);
            collect_value_idents(&ideal.node, out);
            if let Some(s) = simulator {
                collect_value_idents(&s.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Lambda { .. } => {}
        _ => {}
    }
}

pub(super) fn expr_head_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            expr_head_name(&base.node).map(|b| format!("{b}.{field}"))
        }
        Expr::Call { callee, .. } => expr_head_name(&callee.node),
        Expr::Index { base, .. } => expr_head_name(&base.node),
        _ => None,
    }
}

pub(super) fn is_uniform_sample_dist_expr(expr: &Expr) -> bool {
    let Some(head) = expr_head_name(expr) else {
        return false;
    };
    let head = head.rsplit('.').next().unwrap_or(&head);
    head.starts_with("Bits")
        || head.starts_with("BitVec")
        || head.starts_with("Z_")
        || head.starts_with("Zq")
        || head.starts_with("ZMod")
        || head.starts_with("F_")
        || head.starts_with("uniform")
        || head.starts_with("Byte")
        || head.starts_with("Bytes")
        || head.starts_with("Alpha26")
}

pub(super) fn bits_width_from_dist_expr(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Call { callee, args, .. } => {
            let name = format_expr_compact(&callee.node);
            if matches!(name.as_str(), "Bits" | "BitVec" | "bits") {
                if let Some(a) = args.first()
                    && let Expr::Int(n) = &a.value.node
                    && *n > 0
                {
                    return u64::try_from(*n).ok();
                }
            }
            if name == "uniform" {
                return args.first().and_then(|a| bits_width_from_dist_expr(&a.value.node));
            }
            None
        }
        _ => None,
    }
}

pub(super) fn expr_bit_width(expr: &Expr, widths: &BTreeMap<String, Option<u64>>) -> Option<u64> {
    match expr {
        Expr::Bits { width: Some(w), .. } if *w > 0 => Some(*w as u64),
        Expr::Ident(s) => widths.get(s).copied().flatten(),
        Expr::Binary { op, lhs, rhs } if matches!(op, BinOp::Xor | BinOp::BitAnd | BinOp::BitOr) => {
            let l = expr_bit_width(&lhs.node, widths);
            let r = expr_bit_width(&rhs.node, widths);
            match (l, r) {
                (Some(a), Some(b)) if a == b => Some(a),
                (Some(a), None) | (None, Some(a)) => Some(a),
                _ => None,
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = format_expr_compact(&callee.node);
            if matches!(name.as_str(), "xor_bytes" | "xor") {
                let w = args.iter().filter_map(|a| expr_bit_width(&a.value.node, widths)).collect::<Vec<_>>();
                if let Some(first) = w.first().copied() {
                    if w.iter().all(|x| *x == first) { Some(first) } else { None }
                } else { None }
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Compile high-level algebraic/distributional `.oven` rewrite tactic names into concrete
/// `CryptoLang` s-expression equivalence obligations that MUST be proved & replayed by `proofoven-rewrite`.
pub(super) fn algebraic_obligation_for_hint(hint: &str) -> Option<(&'static str, &'static str)> {
    match hint {
        "group_exp_comm" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add b a))")),
        "elgamal_hom_correct" => Some(("(gmul (gexp g a) (gexp g b))", "(gexp g (add a b))")),
        "bijective_reparam" => Some((
            "(sample r $zq$17 (gexp g$grp$17 (add r x$t$z$17)))",
            "(sample r $zq$17 (gexp g$grp$17 r))",
        )),
        "otp_perfect" => Some((
            "(sample k $bits$128 (xor k m$t$b$128))",
            "(sample k $bits$128 k)",
        )),
        "shamir_blind" | "shamir_perfect" | "vigenere_otp" => Some((
            "(sample k $zq$17 (add k m$t$z$17))",
            "(sample k $zq$17 k)",
        )),
        _ => None,
    }
}

pub(super) fn mentions_rom_or_fs(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    low.contains("randomoracle")
        || low.contains("fiatshamir")
        || low.contains("fiat_shamir")
        || low
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|tok| matches!(tok, "rom" | "qrom" | "lazyro" | "eagerro" | "fs"))
}

pub(super) fn mentions_zkp(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    low.contains("zkp")
        || low.contains("sigma")
        || low.contains("hvzk")
        || low.contains("knowledgesoundness")
}

pub(super) fn is_public_coin_challenge(party: &str, var: &str) -> bool {
    let is_verifier = matches!(party, "V" | "Verifier" | "verifier");
    let lower = var.to_ascii_lowercase();
    is_verifier && matches!(lower.as_str(), "c" | "e" | "chal" | "challenge")
}

pub(super) fn collect_direct_wire_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            for e in elems {
                collect_direct_wire_idents(&e.node, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_input_pattern_vars(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Ident(name) => out.push(name.clone()),
        Expr::Call { args, .. } => {
            for a in args {
                collect_input_pattern_vars(&a.value.node, out);
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            for e in elems {
                collect_input_pattern_vars(&e.node, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(super) fn find_prob_card_weight(expr: &Expr, span: Span) -> Option<(&'static str, Span)> {
    match expr {
        Expr::Prob(inner) => Some(("Pr[...]", inner.span)),
        Expr::Card(inner) => Some(("|...|", inner.span)),
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            find_prob_card_weight(&expr.node, expr.span)
        }
        Expr::Binary { lhs, rhs, .. } => {
            find_prob_card_weight(&lhs.node, lhs.span)
                .or_else(|| find_prob_card_weight(&rhs.node, rhs.span))
        }
        Expr::Call { callee, using, args } => find_prob_card_weight(&callee.node, callee.span)
            .or_else(|| {
                using
                    .iter()
                    .find_map(|(_, e)| find_prob_card_weight(&e.node, e.span))
            })
            .or_else(|| {
                args.iter()
                    .find_map(|a| find_prob_card_weight(&a.value.node, a.value.span))
            }),
        Expr::Field { base, .. } => find_prob_card_weight(&base.node, base.span),
        Expr::Index { base, index } => find_prob_card_weight(&base.node, base.span)
            .or_else(|| find_prob_card_weight(&index.node, index.span)),
        Expr::Slice {
            base, start, end, ..
        } => find_prob_card_weight(&base.node, base.span)
            .or_else(|| {
                start
                    .as_ref()
                    .and_then(|e| find_prob_card_weight(&e.node, e.span))
            })
            .or_else(|| {
                end.as_ref()
                    .and_then(|e| find_prob_card_weight(&e.node, e.span))
            }),
        Expr::Range { start, end, .. } => find_prob_card_weight(&start.node, start.span)
            .or_else(|| find_prob_card_weight(&end.node, end.span)),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().find_map(|e| find_prob_card_weight(&e.node, e.span))
        }
        Expr::Map(xs) => xs.iter().find_map(|(k, v)| {
            find_prob_card_weight(&k.node, k.span)
                .or_else(|| find_prob_card_weight(&v.node, v.span))
        }),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => find_prob_card_weight(&elem.node, elem.span)
            .or_else(|| find_prob_card_weight(&iter.node, iter.span))
            .or_else(|| {
                filter
                    .as_ref()
                    .and_then(|f| find_prob_card_weight(&f.node, f.span))
            }),
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => find_prob_card_weight(&e.node, e.span),
            LambdaBody::Block(stmts) => stmts.iter().find_map(|st| match &st.node {
                Stmt::Assign { value, .. } => find_prob_card_weight(&value.node, value.span),
                Stmt::Sample { dist, .. } => find_prob_card_weight(&dist.node, dist.span),
                Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Yield(e) | Stmt::Output(e) => {
                    find_prob_card_weight(&e.node, e.span)
                }
                _ => None,
            }),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => find_prob_card_weight(&cond.node, cond.span)
            .or_else(|| find_prob_card_weight(&then_expr.node, then_expr.span))
            .or_else(|| find_prob_card_weight(&else_expr.node, else_expr.span)),
        Expr::Realizes { proto, func } => find_prob_card_weight(&proto.node, proto.span)
            .or_else(|| find_prob_card_weight(&func.node, func.span)),
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => find_prob_card_weight(&construction.node, construction.span)
            .or_else(|| find_prob_card_weight(&ideal.node, ideal.span))
            .or_else(|| {
                simulator
                    .as_ref()
                    .and_then(|s| find_prob_card_weight(&s.node, s.span))
            }),
        _ => {
            let _ = span;
            None
        }
    }
}

pub(super) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => collect_expr_idents(&inner.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_idents(&callee.node, out);
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            for it in items {
                collect_expr_idents(&it.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_claim_anchors(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Binary { lhs, rhs, .. } => {
            out.insert(format_expr_compact(&lhs.node));
            out.insert(format_expr_compact(&rhs.node));
            collect_claim_anchors(&lhs.node, out);
            collect_claim_anchors(&rhs.node, out);
        }
        Expr::Realizes { proto, func } => {
            out.insert(format_expr_compact(&proto.node));
            out.insert(format_expr_compact(&func.node));
            collect_claim_anchors(&proto.node, out);
            collect_claim_anchors(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            out.insert(format_expr_compact(&construction.node));
            out.insert(format_expr_compact(&ideal.node));
            collect_claim_anchors(&construction.node, out);
            collect_claim_anchors(&ideal.node, out);
            if let Some(sim) = simulator {
                out.insert(format_expr_compact(&sim.node));
                collect_claim_anchors(&sim.node, out);
            }
        }
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Call { callee, .. } => {
            out.insert(format_expr_compact(&callee.node));
            out.insert(format_expr_compact(expr));
        }
        _ => {
            out.insert(format_expr_compact(expr));
        }
    }
}

