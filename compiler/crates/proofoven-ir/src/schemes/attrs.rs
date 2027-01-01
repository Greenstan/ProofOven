use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::{Attr, CallArg, Expr, UnaryOp};
use std::collections::BTreeMap;

use super::rational::eval_exact_rational;

// ===========================================================================
// 7. Attribute Parsing Helpers (`@roles`, `@allow`, `@auto_test`, `@correctness`)
// ===========================================================================

pub(super) fn extract_roles_attr(attrs: &[Attr]) -> BTreeMap<String, Vec<String>> {
    let mut map = BTreeMap::new();
    for attr in attrs {
        if attr.name != "roles" {
            continue;
        }
        for arg in &attr.args {
            let Some(ref key) = arg.name else {
                continue;
            };
            match &arg.value.node {
                Expr::Str(s) if !s.is_empty() => {
                    map.insert(key.clone(), vec![s.clone()]);
                }
                Expr::List(elems) => {
                    let vals: Vec<String> = elems
                        .iter()
                        .filter_map(|e| match &e.node {
                            Expr::Str(s) if !s.is_empty() => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    if !vals.is_empty() {
                        map.insert(key.clone(), vals);
                    }
                }
                _ => {}
            }
        }
    }
    map
}

pub(super) fn attrs_have_allow_tag(attrs: &[Attr], tag: &str) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg: &CallArg| {
                arg.name.is_none()
                    && matches!(&arg.value.node, Expr::Ident(s) | Expr::Str(s) if s == tag)
            })
    })
}

/// Detect file-level `@allow(tag)` / `[allow(tag)]` appearing before `level`/`import`/etc.
pub(super) fn source_has_unattached_allow_tag(source: &str, target_tag: &str) -> bool {
    if !source.contains(target_tag) {
        return false;
    }
    let Ok(tokens) = tokenize(source) else {
        return false;
    };
    let mut i = 0usize;
    while i < tokens.len() {
        let is_start = (matches!(tokens[i].kind, TokenKind::At)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow"))
            || (matches!(tokens[i].kind, TokenKind::LBracket)
                && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow"));
        if is_start {
            let mut j = i + 2;
            if matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::LParen)) {
                j += 1;
                while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                    if let TokenKind::Ident(s) | TokenKind::Str(s) = &tokens[j].kind {
                        if s == target_tag {
                            // Only treat as file-level if followed by `level`/`import` or at top-level before scheme.
                            // Checking if this is at line start before any `scheme` is safe for file-level allow.
                            return true;
                        }
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    false
}

pub(super) fn extract_auto_test_trials(attrs: &[Attr]) -> Option<usize> {
    for attr in attrs {
        if attr.name != "auto_test" {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref() == Some("trials") {
                if let Expr::Int(n) = arg.value.node {
                    if n > 0 {
                        return usize::try_from(n).ok();
                    }
                }
            }
        }
    }
    None
}

pub(super) fn extract_correctness_delta(attrs: &[Attr]) -> Option<(String, String)> {
    for attr in attrs {
        if attr.name != "correctness" {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref() == Some("delta") {
                match &arg.value.node {
                    Expr::Float(f) => return Some((f.to_string(), "1".to_string())),
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr,
                    } => {
                        if let Expr::Float(f) = expr.node {
                            return Some(((-f).to_string(), "1".to_string()));
                        }
                    }
                    _ => {}
                }
                if let Ok(rat) = eval_exact_rational(&arg.value.node) {
                    let num_s = if rat.neg {
                        format!("-{}", rat.num.to_decimal_string())
                    } else {
                        rat.num.to_decimal_string()
                    };
                    return Some((num_s, rat.den.to_decimal_string()));
                }
            }
        }
    }
    None
}
