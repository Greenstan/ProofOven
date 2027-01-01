use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn is_lambda_paren(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_at(i + 1).kind, TokenKind::FatArrow);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn parse_lambda_expr(&mut self) -> Spanned<Expr> {
        let start = self.peek().span;
        let params = self.parse_param_list();
        self.expect(TokenKind::FatArrow, "'=>'");
        let body = self.parse_lambda_body();
        let end = self.prev_span();
        Spanned::new(Expr::Lambda { params, body }, start.merge(end))
    }

    pub(super) fn parse_lambda_body(&mut self) -> LambdaBody {
        if self.check(&TokenKind::Colon) {
            let colon_span = self.peek().span;
            let errs_before = self.errors.len();
            let body = self.parse_stmt_block();
            if body.is_empty() && self.errors.len() == errs_before {
                self.error_at(
                    colon_span.merge(self.prev_span()),
                    "lambda block body cannot be empty".to_string(),
                    Some("Add at least one statement or expression to the lambda body.".to_string()),
                );
            }
            LambdaBody::Block(body)
        } else if self.check(&TokenKind::LBrace) && self.looks_like_lambda_block() {
            LambdaBody::Block(self.parse_braced_stmt_block())
        } else {
            LambdaBody::Expr(Box::new(self.parse_expr()))
        }
    }

    fn looks_like_lambda_block(&self) -> bool {
        // Distinguish `(x) => { a: 1 }` / `{ a, b }` (map/set) from `(x) => { stmts }` (block).
        if matches!(self.peek_at(1).kind, TokenKind::RBrace) {
            return true;
        }
        let mut depth = 0usize;
        let mut i = 1usize;
        let mut has_colon = false;
        let mut has_comma = false;
        let mut has_semi = false;
        let mut has_assign = false;
        while self.pos + i < self.tokens.len() {
            match &self.peek_at(i).kind {
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace if depth == 0 => break,
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => depth -= 1,
                TokenKind::Semicolon if depth == 0 => {
                    has_semi = true;
                    break;
                }
                TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::PercentEq
                | TokenKind::XorEq
                | TokenKind::AmpEq
                | TokenKind::PipeEq
                | TokenKind::ShlEq
                | TokenKind::ShrEq
                | TokenKind::SampleArrow
                | TokenKind::LeftArrow
                    if depth == 0 =>
                {
                    has_assign = true;
                    break;
                }
                TokenKind::Colon if depth == 0 => has_colon = true,
                TokenKind::Comma if depth == 0 => has_comma = true,
                TokenKind::Eof => break,
                _ => {}
            }
            i += 1;
        }
        if has_semi || has_assign {
            return true;
        }
        if has_colon || has_comma {
            return false;
        }
        true
    }

    /// Scans forward from a `|` token inside `[...]` or `{...}` to see whether
    /// it separates a comprehension element from `<pattern> in <iter>`.
    /// Detect a second `| pattern in ...` generator in a comprehension and return its span.
    fn extra_comprehension_generator_span(&self, close_kind: &TokenKind) -> Option<Span> {
        let close_disc = std::mem::discriminant(close_kind);
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            let k = &self.peek_at(i).kind;
            match k {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                TokenKind::Eof => return None,
                TokenKind::Pipe if depth == 0 => {
                    let pipe_span = self.peek_at(i).span;
                    let mut j = i + 1;
                    let mut inner_depth = 0usize;
                    while self.pos + j < self.tokens.len() {
                        match &self.peek_at(j).kind {
                            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                                inner_depth += 1;
                            }
                            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                                if inner_depth == 0 {
                                    break;
                                }
                                inner_depth -= 1;
                            }
                            TokenKind::In if inner_depth == 0 => return Some(pipe_span),
                            TokenKind::Eof => break,
                            _ => {}
                        }
                        j += 1;
                    }
                }
                _ => {}
            }
            if depth == 0 && std::mem::discriminant(k) == close_disc {
                return None;
            }
            i += 1;
        }
        None
    }

    /// Reject the parsed-but-semantically-unimplemented quantum binding forms
    /// `<- query`, `<- measure`, and `<- measure_proj` with an explicit diagnostic.
    pub(super) fn reject_unsupported_quantum_binding(&mut self) -> Option<Spanned<Expr>> {
        let tok = self.peek().clone();
        let kw = match &tok.kind {
            TokenKind::Ident(s)
                if matches!(s.as_str(), "query" | "measure" | "measure_proj") =>
            {
                s.clone()
            }
            _ => return None,
        };
        self.error_at(
            tok.span,
            format!(
                "unsupported quantum binding `<- {kw}`: `{kw}` has no runtime/evaluator semantics"
            ),
            Some(
                "Use the implemented `q_measure(...)` / measurement functions, or remove this unsupported form."
                    .to_string(),
            ),
        );
        let mut depth = 0i32;
        while !self.is_eof() {
            match &self.peek().kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    depth += 1;
                    self.advance();
                }
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    self.advance();
                }
                TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent if depth == 0 => {
                    break;
                }
                _ => {
                    self.advance();
                }
            }
        }
        Some(Spanned::new(
            Expr::Ident("<unsupported-quantum>".to_string()),
            tok.span,
        ))
    }

    pub(super) fn is_comprehension_bar(&self, close_kind: &TokenKind) -> bool {
        if !matches!(self.peek().kind, TokenKind::Pipe) {
            return false;
        }
        let close_disc = std::mem::discriminant(close_kind);
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            let k = &self.peek_at(i).kind;
            if depth == 0 && std::mem::discriminant(k) == close_disc {
                return false;
            }
            match k {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::In if depth == 0 => return true,
                TokenKind::Comma if depth == 0 => return false,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn parse_list_or_comp(&mut self) -> Spanned<Expr> {
        let prev_comp = self.stop_before_comp_close.take();
        let out = self.parse_list_or_comp_inner();
        self.stop_before_comp_close = prev_comp;
        out
    }

    fn parse_list_or_comp_inner(&mut self) -> Spanned<Expr> {
        let start = self.advance().span; // '['
        if self.check(&TokenKind::RBracket) {
            let end = self.advance().span;
            return Spanned::new(Expr::List(Vec::new()), start.merge(end));
        }

        // Parse element expression; stop before `|` if it is a comprehension separator.
        let elem = self.parse_expr_stopping_at_comp(&TokenKind::RBracket);
        if self.is_comprehension_bar(&TokenKind::RBracket) {
            self.advance(); // '|'
            let var = self.parse_pattern();
            self.expect(TokenKind::In, "'in'");
            if let Some(span) = self.extra_comprehension_generator_span(&TokenKind::RBracket) {
                self.error_at(
                    span,
                    "multiple generators in a comprehension are not supported".to_string(),
                    Some("Use nested comprehensions or an explicit loop.".to_string()),
                );
            }
            let iter = self.parse_expr();
            let filter = if self.eat(&TokenKind::Comma).is_some()
                || self.eat(&TokenKind::If).is_some()
            {
                Some(Box::new(self.parse_expr()))
            } else {
                None
            };
            let end = self
                .expect(TokenKind::RBracket, "']'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(
                Expr::ListComp {
                    elem: Box::new(elem),
                    var,
                    iter: Box::new(iter),
                    filter,
                },
                start.merge(end),
            );
        }

        let mut elems = vec![elem];
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RBracket) {
                break;
            }
            elems.push(self.parse_expr());
        }
        let end = self
            .expect(TokenKind::RBracket, "']'")
            .map(|t| t.span)
            .unwrap_or_else(|| self.prev_span());
        Spanned::new(Expr::List(elems), start.merge(end))
    }

    pub(super) fn parse_brace_expr(&mut self) -> Spanned<Expr> {
        let prev_comp = self.stop_before_comp_close.take();
        let out = self.parse_brace_expr_inner();
        self.stop_before_comp_close = prev_comp;
        out
    }

    fn parse_brace_expr_inner(&mut self) -> Spanned<Expr> {
        let start = self.advance().span; // '{'
        if self.check(&TokenKind::RBrace) {
            let end = self.advance().span;
            return Spanned::new(Expr::Set(Vec::new()), start.merge(end));
        }

        let first = self.parse_expr_stopping_at_comp(&TokenKind::RBrace);
        if self.is_comprehension_bar(&TokenKind::RBrace) {
            self.advance(); // '|'
            let var = self.parse_pattern();
            self.expect(TokenKind::In, "'in'");
            if let Some(span) = self.extra_comprehension_generator_span(&TokenKind::RBrace) {
                self.error_at(
                    span,
                    "multiple generators in a comprehension are not supported".to_string(),
                    Some("Use nested comprehensions or an explicit loop.".to_string()),
                );
            }
            let iter = self.parse_expr();
            let filter = if self.eat(&TokenKind::Comma).is_some()
                || self.eat(&TokenKind::If).is_some()
            {
                Some(Box::new(self.parse_expr()))
            } else {
                None
            };
            let end = self
                .expect(TokenKind::RBrace, "'}'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(
                Expr::SetComp {
                    elem: Box::new(first),
                    var,
                    iter: Box::new(iter),
                    filter,
                },
                start.merge(end),
            );
        }

        if self.eat(&TokenKind::Colon).is_some() {
            let val = self.parse_expr();
            let mut pairs = vec![(first, val)];
            while self.eat(&TokenKind::Comma).is_some() {
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                let k = self.parse_expr();
                self.expect(TokenKind::Colon, "':'");
                let v = self.parse_expr();
                pairs.push((k, v));
            }
            let end = self
                .expect(TokenKind::RBrace, "'}'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(Expr::Map(pairs), start.merge(end));
        }

        let mut elems = vec![first];
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RBrace) {
                break;
            }
            elems.push(self.parse_expr());
        }
        let end = self
            .expect(TokenKind::RBrace, "'}'")
            .map(|t| t.span)
            .unwrap_or_else(|| self.prev_span());
        Spanned::new(Expr::Set(elems), start.merge(end))
    }

    fn parse_expr_stopping_at_comp(&mut self, close_kind: &TokenKind) -> Spanned<Expr> {
        let prev = self.stop_before_comp_close.replace(close_kind.clone());
        let expr = self.parse_expr();
        self.stop_before_comp_close = prev;
        expr
    }
}
