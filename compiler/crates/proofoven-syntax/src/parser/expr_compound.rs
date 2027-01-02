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
        } else if self.check(&TokenKind::LBrace) && self.looks_like_braced_stmt_block() {
            LambdaBody::Block(self.parse_braced_stmt_block())
        } else {
            LambdaBody::Expr(Box::new(self.parse_expr()))
        }
    }

    /// Distinguish `{ stmts }` blocks from `{ k: v }`, `{ a, b }`, `{ n }`, and `{ x | x in xs }`
    /// literals for both lambdas and `match` arms (R5-SYN-06).
    pub(super) fn looks_like_braced_stmt_block(&self) -> bool {
        if matches!(self.peek_at(1).kind, TokenKind::RBrace) {
            return true;
        }
        if self.starts_braced_stmt_at(1) {
            return true;
        }
        let mut depth = 0usize;
        let mut i = 1usize;
        let mut has_colon = false;
        let mut has_comma = false;
        while self.pos + i < self.tokens.len() {
            match &self.peek_at(i).kind {
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace if depth == 0 => break,
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => depth -= 1,
                TokenKind::Semicolon
                | TokenKind::Eq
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
                    return true;
                }
                TokenKind::Pipe if depth == 0 && self.is_comprehension_bar_at(i, &TokenKind::RBrace) => {
                    return false;
                }
                TokenKind::Colon if depth == 0 => has_colon = true,
                TokenKind::Comma if depth == 0 => has_comma = true,
                TokenKind::Eof => break,
                _ => {}
            }
            i += 1;
        }
        if has_colon || has_comma {
            return false;
        }
        // Single expression in braces (e.g. `(n) => { n }` or `0 => { 1 }`) is a Set literal.
        false
    }

    fn starts_braced_stmt_at(&self, offset: usize) -> bool {
        match &self.peek_at(offset).kind {
            TokenKind::For
            | TokenKind::While
            | TokenKind::Loop
            | TokenKind::Match
            | TokenKind::Return
            | TokenKind::Break
            | TokenKind::Continue
            | TokenKind::Verify
            | TokenKind::Abort
            | TokenKind::Send => true,
            TokenKind::If => {
                let mut depth = 0usize;
                let mut j = offset + 1;
                while self.pos + j < self.tokens.len() {
                    match &self.peek_at(j).kind {
                        TokenKind::Colon | TokenKind::LBrace if depth == 0 => return true,
                        TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                        TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace if depth == 0 => {
                            return false;
                        }
                        TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => depth -= 1,
                        TokenKind::Then if depth == 0 => return false,
                        TokenKind::Eof => return false,
                        _ => {}
                    }
                    j += 1;
                }
                false
            }
            TokenKind::Ident(s) => match s.as_str() {
                "let" => {
                    self.check_kw_at(offset + 1, "mut")
                        || matches!(
                            self.peek_at(offset + 1).kind,
                            TokenKind::Ident(_) | TokenKind::LParen
                        )
                }
                "assert" | "print" | "log" | "deliver" | "leak" | "time" | "bigo" | "big_o"
                | "plot" => matches!(self.peek_at(offset + 1).kind, TokenKind::LParen),
                "step" => self.check_kw_at(offset + 1, "round"),
                "field" => {
                    self.is_ident_at(offset + 1)
                        && matches!(self.peek_at(offset + 2).kind, TokenKind::Eq)
                }
                "output" | "yield" => !matches!(
                    self.peek_at(offset + 1).kind,
                    TokenKind::RBrace
                        | TokenKind::Comma
                        | TokenKind::Colon
                        | TokenKind::Eq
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
                ),
                _ => false,
            },
            _ => false,
        }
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
        self.is_comprehension_bar_at(0, close_kind)
    }

    fn is_comprehension_bar_at(&self, offset: usize, close_kind: &TokenKind) -> bool {
        if !matches!(self.peek_at(offset).kind, TokenKind::Pipe) {
            return false;
        }
        let close_disc = std::mem::discriminant(close_kind);
        let mut depth = 0usize;
        let mut i = offset + 1;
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
        let prev_braced = self.in_braced_block;
        self.in_braced_block = false;
        let out = self.parse_list_or_comp_inner();
        self.in_braced_block = prev_braced;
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
        while self.eat(&TokenKind::Comma).is_some() && !self.nesting_limit_hit {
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
        let prev_braced = self.in_braced_block;
        self.in_braced_block = false;
        let out = self.parse_brace_expr_inner();
        self.in_braced_block = prev_braced;
        self.stop_before_comp_close = prev_comp;
        out
    }

    fn parse_map_key_or_expr(&mut self, stop_at_comp: bool) -> Spanned<Expr> {
        // Match lexer `is_colon_separator_context`: in `{ 256:8, 1:0 }`, a contiguous
        // `Int:Int` followed immediately by `,` or `}` is a map `key:value` entry,
        // not a bit-width literal `val:width`.
        if matches!(self.peek().kind, TokenKind::Int { .. })
            && matches!(self.peek_at(1).kind, TokenKind::Colon)
            && matches!(self.peek_at(2).kind, TokenKind::Int { radix: 10, .. })
            && self.peek_at(1).span.start == self.peek().span.end
            && self.peek_at(2).span.start == self.peek_at(1).span.end
            && matches!(self.peek_at(3).kind, TokenKind::Comma | TokenKind::RBrace)
        {
            let tok = self.advance();
            if let TokenKind::Int { raw, radix } = tok.kind {
                return Spanned::new(super::expr_primary::parse_int_expr(&raw, radix), tok.span);
            }
        }
        if stop_at_comp {
            self.parse_expr_stopping_at_comp(&TokenKind::RBrace)
        } else {
            self.parse_expr()
        }
    }

    fn parse_brace_expr_inner(&mut self) -> Spanned<Expr> {
        let start = self.advance().span; // '{'
        if self.check(&TokenKind::RBrace) {
            let end = self.advance().span;
            return Spanned::new(Expr::Set(Vec::new()), start.merge(end));
        }

        let first = self.parse_map_key_or_expr(true);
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
            while self.eat(&TokenKind::Comma).is_some() && !self.nesting_limit_hit {
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                let k = self.parse_map_key_or_expr(false);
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
        while self.eat(&TokenKind::Comma).is_some() && !self.nesting_limit_hit {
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
