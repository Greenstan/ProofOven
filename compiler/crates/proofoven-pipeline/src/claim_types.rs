//! Claim data structures, concrete bound parser, and notion/scheme AST collectors.

use proofoven_syntax::{BinOp, Expr, Span, Spanned, TopDecl};
use std::collections::BTreeSet;

/// Extracted security claim from an `.oven` specification for claim-gated `oven bake`.
#[derive(Debug, Clone)]
pub struct ExtractedClaim {
    pub kind: &'static str,
    pub name: String,
    pub claim_text: String,
    pub threat_text: String,
    pub numeric_bound: Option<f64>,
    /// Canonical notion name when this claim came from `claim: S is N`.
    pub notion: Option<String>,
    /// Optional transitive call-graph scope of function/identifier names referenced by
    /// this claim's declared game/protocol/scheme body. `None` means unscoped.
    pub scoped_targets: Option<BTreeSet<String>>,
}

#[derive(Debug, Clone, Default)]
pub struct ClaimSet {
    pub claims: Vec<ExtractedClaim>,
    pub checked_default_notions: Vec<String>,
    pub has_non_scheme_claims: bool,
}

/// Parse a concrete non-negative numeric advantage bound expression such as
/// `2^-128`, `1/1000`, `0.001`, or `(1 + 3) * 2^-64`.
pub fn parse_concrete_numeric_bound(raw: &str) -> Option<f64> {
    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }
    impl<'a> Parser<'a> {
        fn peek(&self) -> Option<u8> {
            self.bytes.get(self.pos).copied()
        }
        fn parse_expr(&mut self) -> Option<f64> {
            let mut acc = self.parse_term()?;
            loop {
                match self.peek() {
                    Some(b'+') => {
                        self.pos += 1;
                        let rhs = self.parse_term()?;
                        acc += rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    Some(b'-') => {
                        self.pos += 1;
                        let rhs = self.parse_term()?;
                        acc -= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    _ => break,
                }
            }
            Some(acc)
        }
        fn parse_term(&mut self) -> Option<f64> {
            let mut acc = self.parse_unary()?;
            loop {
                match self.peek() {
                    Some(b'*') => {
                        self.pos += 1;
                        let rhs = self.parse_unary()?;
                        acc *= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    Some(b'/') => {
                        self.pos += 1;
                        let rhs = self.parse_unary()?;
                        if rhs == 0.0 || !rhs.is_finite() {
                            return None;
                        }
                        acc /= rhs;
                        if !acc.is_finite() {
                            return None;
                        }
                    }
                    _ => break,
                }
            }
            Some(acc)
        }
        fn parse_unary(&mut self) -> Option<f64> {
            match self.peek() {
                Some(b'+') => {
                    self.pos += 1;
                    self.parse_unary()
                }
                Some(b'-') => {
                    self.pos += 1;
                    let v = -self.parse_unary()?;
                    v.is_finite().then_some(v)
                }
                _ => self.parse_power(),
            }
        }
        fn parse_power(&mut self) -> Option<f64> {
            let base = self.parse_primary()?;
            if self.peek() == Some(b'^') {
                self.pos += 1;
                let exp = self.parse_unary()?;
                if !exp.is_finite() {
                    return None;
                }
                let v = base.powf(exp);
                v.is_finite().then_some(v)
            } else {
                Some(base)
            }
        }
        fn parse_primary(&mut self) -> Option<f64> {
            if self.peek() == Some(b'(') {
                self.pos += 1;
                let v = self.parse_expr()?;
                if self.peek() != Some(b')') {
                    return None;
                }
                self.pos += 1;
                Some(v)
            } else {
                self.parse_number()
            }
        }
        fn parse_number(&mut self) -> Option<f64> {
            let start = self.pos;
            let mut has_digits = false;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                has_digits = true;
                self.pos += 1;
            }
            if self.peek() == Some(b'.') {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    has_digits = true;
                    self.pos += 1;
                }
            }
            if !has_digits {
                return None;
            }
            if matches!(self.peek(), Some(b'e' | b'E')) {
                self.pos += 1;
                if matches!(self.peek(), Some(b'+' | b'-')) {
                    self.pos += 1;
                }
                let exp_start = self.pos;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
                if self.pos == exp_start {
                    return None;
                }
            }
            let slice = std::str::from_utf8(&self.bytes[start..self.pos]).ok()?;
            let v = slice.parse::<f64>().ok()?;
            v.is_finite().then_some(v)
        }
    }
    let compact: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.is_empty() {
        return None;
    }
    let mut parser = Parser {
        bytes: compact.as_bytes(),
        pos: 0,
    };
    let val = parser.parse_expr()?;
    if parser.pos != parser.bytes.len() || !val.is_finite() || val < 0.0 {
        return None;
    }
    Some(if val == 0.0 { 0.0 } else { val })
}

pub(crate) fn expr_claim_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            let base = expr_claim_name(&base.node)?;
            Some(format!("{base}.{field}"))
        }
        Expr::Call { callee, .. } => expr_claim_name(&callee.node),
        _ => None,
    }
}

pub(crate) fn canonical_notion_key(raw: &str) -> String {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix("std.notions.").unwrap_or(trimmed);
    let base = stripped.split('(').next().unwrap_or(stripped).trim();
    base.replace('-', "_").to_ascii_uppercase()
}

fn levenshtein_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            cur[j + 1] = (prev[j + 1] + 1).min(cur[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

pub(crate) fn suggest_close_names(needle: &str, candidates: &[String]) -> Vec<String> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = (needle_low.chars().count() / 3).clamp(2, 4);
    let mut scored: Vec<(usize, String)> = candidates
        .iter()
        .map(|c| {
            (
                levenshtein_distance(&needle_low, &c.to_ascii_lowercase()),
                c.clone(),
            )
        })
        .filter(|(dist, cand)| *dist <= max_dist && !cand.eq_ignore_ascii_case(needle))
        .collect();
    scored.sort_by(|(da, ca), (db, cb)| da.cmp(db).then_with(|| ca.cmp(cb)));
    scored.into_iter().take(3).map(|(_, c)| c).collect()
}

pub(crate) fn collect_games_in_ast(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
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

pub(crate) fn collect_scheme_names_in_ast(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    collect_scheme_names_in_ast_qualified(items, &[], out);
}

#[derive(Debug, Clone)]
pub(crate) struct NotionClaimLoc {
    pub(crate) theorem_ordinal: usize,
    pub(crate) qualified_theorem_name: String,
    pub(crate) module_path: Option<String>,
    pub(crate) scheme_name: String,
    pub(crate) notion_raw: String,
    pub(crate) scheme_span: Span,
    pub(crate) notion_span: Span,
}

fn collect_notion_claims_in_ast_inner(
    items: &[Spanned<TopDecl>],
    module_stack: &mut Vec<String>,
    next_thm_ordinal: &mut usize,
    out: &mut Vec<NotionClaimLoc>,
) {
    for item in items {
        match &item.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let ord = *next_thm_ordinal;
                *next_thm_ordinal += 1;
                if let Some(claim) = &headers.claim
                    && let Expr::Binary {
                        op: BinOp::IsNotion,
                        lhs,
                        rhs,
                    } = &claim.node
                {
                    let scheme_name = expr_claim_name(&lhs.node).unwrap_or_else(|| "<scheme>".into());
                    let notion_raw = expr_claim_name(&rhs.node).unwrap_or_else(|| "<notion>".into());
                    let module_path = (!module_stack.is_empty()).then(|| module_stack.join("."));
                    let qualified_theorem_name = match module_path {
                        Some(ref m) => format!("{m}.{name}"),
                        None => name.clone(),
                    };
                    out.push(NotionClaimLoc {
                        theorem_ordinal: ord,
                        qualified_theorem_name,
                        module_path,
                        scheme_name,
                        notion_raw,
                        scheme_span: lhs.span,
                        notion_span: rhs.span,
                    });
                }
            }
            TopDecl::Module { name, body, .. } => {
                module_stack.push(name.clone());
                collect_notion_claims_in_ast_inner(body, module_stack, next_thm_ordinal, out);
                module_stack.pop();
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_notion_claims_in_ast_inner(body, module_stack, next_thm_ordinal, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn collect_notion_claims_in_ast(
    items: &[Spanned<TopDecl>],
    out: &mut Vec<NotionClaimLoc>,
) {
    let mut module_stack = Vec::new();
    let mut next_thm_ordinal = 0usize;
    collect_notion_claims_in_ast_inner(items, &mut module_stack, &mut next_thm_ordinal, out);
}
