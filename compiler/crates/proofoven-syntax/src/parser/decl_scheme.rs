use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_scheme_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'scheme'
        let name = self.expect_ident("scheme name")?.node;
        if self.eat(&TokenKind::Eq).is_some() {
            let value = self.parse_expr();
            if !matches!(
                value.node,
                Expr::Ident(_) | Expr::Field { .. } | Expr::Call { .. }
            ) {
                self.error_at(
                    value.span,
                    format!(
                        "scheme alias `{name}` must refer to a scheme name, path, or instantiation"
                    ),
                    Some(format!("Write `scheme {name} = BaseScheme`")),
                );
            }
            return Some(Spanned::new(
                TopDecl::SchemeAlias { attrs, name, value },
                start.merge(self.prev_span()),
            ));
        }
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut kinds = Vec::new();
        let mut bounds = Vec::new();
        if self.eat_kw("is").is_some() {
            self.parse_scheme_kind_list(&mut kinds);
        } else if self.looks_like_legacy_scheme_bounds() {
            self.advance(); // ':'
            self.parse_scheme_kind_list(&mut bounds);
        }
        let body = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_scheme_body()
        } else if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            self.parse_indented_scheme_members()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Scheme {
                attrs,
                name,
                params,
                kinds,
                bounds,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn looks_like_legacy_scheme_bounds(&self) -> bool {
        if !self.check(&TokenKind::Colon) {
            return false;
        }
        let mut i = 1usize;
        let mut bound_count = 0usize;
        let mut had_parens = false;
        loop {
            if !matches!(self.peek_at(i).kind, TokenKind::Ident(_)) {
                return false;
            }
            bound_count += 1;
            i += 1;
            if matches!(self.peek_at(i).kind, TokenKind::LParen) {
                had_parens = true;
                let mut depth = 0usize;
                loop {
                    match self.peek_at(i).kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        TokenKind::Newline | TokenKind::Eof => return false,
                        _ => {}
                    }
                    i += 1;
                }
            }
            if matches!(self.peek_at(i).kind, TokenKind::Plus) {
                i += 1;
            } else {
                break;
            }
        }
        match self.peek_at(i).kind {
            TokenKind::Colon => {
                // Distinguish `scheme Bad : PrimeOrderGroup(lambda):\n` from an inline
                // shorthand method `scheme S: encrypt(x): return x`.
                if had_parens && bound_count == 1 {
                    matches!(self.peek_at(i + 1).kind, TokenKind::Newline | TokenKind::Eof)
                } else {
                    true
                }
            }
            TokenKind::LBrace => {
                if had_parens && bound_count == 1 {
                    // Single parameterized item before `{`: treat as legacy bound only if
                    // capitalized (e.g. `PrimeOrderGroup(lambda) { ... }`), otherwise an
                    // inline shorthand method like `encrypt(x) { ... }`.
                    matches!(
                        &self.peek_at(1).kind,
                        TokenKind::Ident(s)
                            if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    )
                } else {
                    true
                }
            }
            _ => false,
        }
    }

    fn parse_scheme_kind_list(&mut self, out: &mut Vec<String>) {
        loop {
            if self.check(&TokenKind::Colon)
                || self.check(&TokenKind::LBrace)
                || self.at_line_end()
            {
                let tok = self.peek().clone();
                self.error_code_at(
                    "E_SCHEME_UNKNOWN_KIND",
                    tok.span,
                    format!("expected scheme kind name, found {}", tok.kind.describe()),
                    Some(format!(
                        "Valid scheme kinds are: {}, Aead.",
                        crate::keywords::SCHEME_KINDS.join(", ")
                    )),
                );
                break;
            }
            if !matches!(self.peek().kind, TokenKind::Ident(_)) {
                let tok = self.advance();
                self.error_code_at(
                    "E_SCHEME_UNKNOWN_KIND",
                    tok.span,
                    format!("expected scheme kind name, found {}", tok.kind.describe()),
                    Some(format!(
                        "Valid scheme kinds are: {}, Aead.",
                        crate::keywords::SCHEME_KINDS.join(", ")
                    )),
                );
                if self.eat(&TokenKind::Plus).is_none() {
                    break;
                }
                continue;
            }
            let kind_start = self.peek().span;
            let _ = self.parse_type();
            let kind_span = kind_start.merge(self.prev_span());
            let kind_text = self.slice_tokens_text(kind_start.start, kind_span.end);
            self.validate_scheme_kind(&kind_text, kind_span);
            out.push(kind_text);
            if self.eat(&TokenKind::Plus).is_none() {
                break;
            }
        }
    }

    fn validate_scheme_kind(&mut self, kind: &str, span: Span) {
        if crate::keywords::is_scheme_kind(kind) || kind.eq_ignore_ascii_case("aead") {
            return;
        }
        let valid_kinds = crate::keywords::SCHEME_KINDS.join(", ");
        let base_name = kind.split(['(', '.', '[']).next().unwrap_or(kind).trim();
        let hint = match closest_scheme_kind(base_name) {
            Some(best) => format!(
                "did you mean '{best}'? Valid scheme kinds are: {valid_kinds}, Aead."
            ),
            None => format!("Valid scheme kinds are: {valid_kinds}, Aead."),
        };
        self.error_code_at(
            "E_SCHEME_UNKNOWN_KIND",
            span,
            format!("unknown scheme kind '{kind}'"),
            Some(hint),
        );
    }

    pub(super) fn parse_impl_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'impl'
        let path = self.parse_dot_path();
        let for_ty = if self.eat(&TokenKind::For).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let where_clause = if self.eat_kw("where").is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_top_decl_block();
        Some(Spanned::new(
            TopDecl::Impl {
                attrs,
                path,
                for_ty,
                where_clause,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }
}

fn closest_scheme_kind(unknown: &str) -> Option<&'static str> {
    if unknown.is_empty() {
        return None;
    }
    let u_lower = unknown.to_ascii_lowercase();
    let max_dist = if u_lower.len() >= 5 { 3 } else { 2 };
    let mut best: Option<(&'static str, usize, usize)> = None;
    for &cand in crate::keywords::SCHEME_KINDS
        .iter()
        .chain(std::iter::once(&"Aead"))
    {
        let ci_dist = levenshtein_distance(&u_lower, &cand.to_ascii_lowercase());
        if ci_dist <= max_dist {
            let exact_dist = levenshtein_distance(unknown, cand);
            let better = match best {
                None => true,
                Some((_, best_ci, best_exact)) => {
                    ci_dist < best_ci || (ci_dist == best_ci && exact_dist < best_exact)
                }
            };
            if better {
                best = Some((cand, ci_dist, exact_dist));
            }
        }
    }
    best.map(|(cand, _, _)| cand)
}

fn levenshtein_distance(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    if a_chars.is_empty() {
        return b_chars.len();
    }
    if b_chars.is_empty() {
        return a_chars.len();
    }
    let mut prev: Vec<usize> = (0..=b_chars.len()).collect();
    let mut curr = vec![0usize; b_chars.len() + 1];
    for (i, &ac) in a_chars.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in b_chars.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1)
                .min(curr[j] + 1)
                .min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_chars.len()]
}
