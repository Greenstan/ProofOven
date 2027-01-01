use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------
    // Statements & Blocks
    // ------------------------------------------------------------------

    pub(super) fn parse_stmt_block(&mut self) -> Vec<Spanned<Stmt>> {
        if self.check(&TokenKind::LBrace) {
            return self.parse_braced_stmt_block();
        }
        let mut stmts = Vec::new();
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return stmts;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(s) = self.parse_stmt() {
                        stmts.push(s);
                        self.require_stmt_terminator(errs_before);
                    } else {
                        self.eat_stmt_end();
                    }
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() && !self.check(&TokenKind::Else) && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(s) = self.parse_stmt() {
                    stmts.push(s);
                }
                if !self.finish_inline_stmt(errs_before, true) {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        stmts
    }

    pub(super) fn parse_braced_stmt_block(&mut self) -> Vec<Spanned<Stmt>> {
        let mut stmts = Vec::new();
        self.expect(TokenKind::LBrace, "'{'");
        let prev = self.in_braced_block;
        self.in_braced_block = true;
        while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(s) = self.parse_stmt() {
                stmts.push(s);
                self.require_stmt_terminator(errs_before);
            } else {
                while self.eat(&TokenKind::Semicolon).is_some() {}
            }
            if self.pos == before && !self.check(&TokenKind::RBrace) {
                if self.errors.len() == errs_before {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("unexpected token {}", tok.kind.describe()),
                        Some("Expected a statement; remove this token or fix the syntax.".to_string()),
                    );
                }
                self.advance();
            }
        }
        self.in_braced_block = prev;
        self.expect(TokenKind::RBrace, "'}'");
        stmts
    }

    pub(super) fn starts_special_stmt(&self) -> bool {
        match &self.peek().kind {
            TokenKind::If
            | TokenKind::For
            | TokenKind::While
            | TokenKind::Loop
            | TokenKind::Match
            | TokenKind::Return
            | TokenKind::Break
            | TokenKind::Continue
            | TokenKind::Verify
            | TokenKind::Abort
            | TokenKind::Send => true,
            TokenKind::Ident(s) => match s.as_str() {
                "print" | "log" | "assert" | "deliver" | "leak" | "time" | "bigo" | "big_o" | "plot" => {
                    matches!(self.peek_at(1).kind, TokenKind::LParen)
                }
                "step" => self.check_kw_at(1, "round"),
                "output" | "yield" => self.starts_expr_after_output_kw(),
                "let" => {
                    self.check_kw_at(1, "mut")
                        || matches!(
                            self.peek_at(1).kind,
                            TokenKind::Ident(_) | TokenKind::LParen
                        )
                }
                "field" => {
                    self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq)
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn starts_expr_after_kw(&self) -> bool {
        !matches!(
            self.peek_at(1).kind,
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
                | TokenKind::PipeGt
                | TokenKind::SampleArrow
                | TokenKind::LeftArrow
                | TokenKind::Colon
                | TokenKind::Dot
                | TokenKind::LBracket
                | TokenKind::LParen
                | TokenKind::Comma
                | TokenKind::Semicolon
                | TokenKind::Newline
                | TokenKind::Dedent
                | TokenKind::Eof
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::RBrace
                | TokenKind::EqEq
                | TokenKind::NotEq
                | TokenKind::Lt
                | TokenKind::Le
                | TokenKind::Gt
                | TokenKind::Ge
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Caret
                | TokenKind::Amp
                | TokenKind::Pipe
                | TokenKind::And
                | TokenKind::Or
                | TokenKind::Xor
                | TokenKind::In
        )
    }

    fn starts_unary_after_kw(&self) -> bool {
        let op = self.peek_at(1);
        let arg = self.peek_at(2);
        matches!(op.kind, TokenKind::Minus)
            && op.span.end == arg.span.start
            && matches!(
                arg.kind,
                TokenKind::Int { .. }
                    | TokenKind::Float { .. }
                    | TokenKind::Ident(_)
                    | TokenKind::LParen
                    | TokenKind::Minus
            )
    }

    fn starts_expr_after_output_kw(&self) -> bool {
        self.starts_expr_after_kw()
            || matches!(self.peek_at(1).kind, TokenKind::LParen)
            || self.starts_unary_after_kw()
            || (matches!(self.peek_at(1).kind, TokenKind::LBracket)
                && self.peek_at(1).span.start > self.peek().span.end)
            || (self.in_proto_block
                && matches!(
                    self.peek_at(1).kind,
                    TokenKind::Minus | TokenKind::Tilde | TokenKind::Bang | TokenKind::Not
                ))
    }

    pub(super) fn parse_stmt(&mut self) -> Option<Spanned<Stmt>> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "statement") {
            return None;
        }
        let res = self.parse_stmt_inner();
        self.leave_nesting();
        res
    }

    fn parse_stmt_inner(&mut self) -> Option<Spanned<Stmt>> {
        let start = self.peek().span;
        match self.peek().kind.clone() {
            TokenKind::If => return Some(self.parse_if_stmt(start)),
            TokenKind::For => return Some(self.parse_for_stmt(start)),
            TokenKind::While => return Some(self.parse_while_stmt(start)),
            TokenKind::Loop => {
                self.advance();
                let errs_before = self.errors.len();
                let body = self.parse_stmt_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        "`loop` body cannot be empty".to_string(),
                        Some("Add at least one statement (e.g. `break`) inside the `loop` body.".to_string()),
                    );
                }
                return Some(Spanned::new(
                    Stmt::Loop { body },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Match => return Some(self.parse_match_stmt(start)),
            TokenKind::Return => {
                self.advance();
                let val = if self.at_line_end() {
                    None
                } else {
                    Some(self.parse_expr())
                };
                return Some(Spanned::new(
                    Stmt::Return(val),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Break => {
                self.advance();
                let val = if self.at_line_end() {
                    None
                } else {
                    Some(self.parse_expr())
                };
                return Some(Spanned::new(
                    Stmt::Break(val),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Continue => {
                self.advance();
                return Some(Spanned::new(Stmt::Continue, start));
            }
            TokenKind::Verify => {
                self.advance();
                let cond = self.parse_expr();
                let abort_msg = if self.eat(&TokenKind::Else).is_some() {
                    self.expect(TokenKind::Abort, "'abort'");
                    self.parse_optional_abort_msg()
                } else {
                    None
                };
                return Some(Spanned::new(
                    Stmt::Verify { cond, abort_msg },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Abort => {
                self.advance();
                let msg = self.parse_optional_abort_msg();
                return Some(Spanned::new(
                    Stmt::Abort(msg),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Send => {
                self.advance();
                let msg = self.parse_expr();
                if !self.eat_kw("to").is_some() {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected 'to' after send message, found {}", tok.kind.describe()),
                        None,
                    );
                }
                let to = self
                    .expect_ident("recipient party")
                    .map(|s| s.node)
                    .unwrap_or_default();
                return Some(Spanned::new(
                    Stmt::Send { msg, to },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Ident(ref kw) => match kw.as_str() {
                "let" if self.starts_special_stmt() => {
                    return Some(self.parse_let_stmt(start));
                }
                "field"
                    if self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq) =>
                {
                    self.advance(); // 'field'
                    let name = self.expect_ident("field name")?.node;
                    self.expect(TokenKind::Eq, "'='");
                    let value = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Assign {
                            pattern: Pattern::Ident(name),
                            ty: None,
                            value,
                        },
                        start.merge(self.prev_span()),
                    ));
                }
                "print" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    let exprs = args.into_iter().map(|a| a.value).collect();
                    return Some(Spanned::new(
                        Stmt::Print(exprs),
                        start.merge(self.prev_span()),
                    ));
                }
                "log" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    let exprs = args.into_iter().map(|a| a.value).collect();
                    return Some(Spanned::new(
                        Stmt::Log(exprs),
                        start.merge(self.prev_span()),
                    ));
                }
                "assert" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let cond = self.parse_expr();
                    let msg = if self.eat(&TokenKind::Comma).is_some() {
                        match self.peek().kind.clone() {
                            TokenKind::Str(s) => {
                                self.advance();
                                Some(s)
                            }
                            _ => {
                                let _ = self.parse_expr();
                                None
                            }
                        }
                    } else {
                        None
                    };
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Assert { cond, msg },
                        start.merge(self.prev_span()),
                    ));
                }
                "deliver" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let party = self
                        .expect_ident("party name")
                        .map(|s| s.node)
                        .unwrap_or_default();
                    self.expect(TokenKind::Comma, "','");
                    let msg = self.parse_expr();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Deliver { party, msg },
                        start.merge(self.prev_span()),
                    ));
                }
                "leak" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Leak(args),
                        start.merge(self.prev_span()),
                    ));
                }
                "leak"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                            | TokenKind::Eof
                    ) =>
                {
                    let kw_tok = self.advance();
                    self.error_at(
                        kw_tok.span,
                        "`leak` statement requires at least one argument".to_string(),
                        Some("Write `leak(<expr>, ...)` (e.g. `leak(msg_len = |m|)`).".to_string()),
                    );
                    return None;
                }
                "output" if self.starts_expr_after_output_kw() => {
                    self.advance();
                    let val = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Output(val),
                        start.merge(self.prev_span()),
                    ));
                }
                "output"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                            | TokenKind::Eof
                    ) =>
                {
                    let kw_tok = self.advance();
                    self.error_at(
                        kw_tok.span,
                        "`output` statement requires a value expression".to_string(),
                        Some("Write `output <expr>` (e.g. `output x`).".to_string()),
                    );
                    return None;
                }
                "yield" if self.starts_expr_after_output_kw() => {
                    self.advance();
                    let val = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Yield(val),
                        start.merge(self.prev_span()),
                    ));
                }
                "step" if self.check_kw_at(1, "round") => {
                    self.advance(); // 'step'
                    self.advance(); // 'round'
                    let round = self.parse_expr();
                    if self.eat_kw("with").is_some() {
                        while !self.at_line_end() {
                            self.advance();
                        }
                    }
                    return Some(Spanned::new(
                        Stmt::StepRound { round },
                        start.merge(self.prev_span()),
                    ));
                }
                "time" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    return Some(self.parse_time_stmt(start));
                }
                "bigo" | "big_o" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    return Some(self.parse_bigo_stmt(start));
                }
                "plot" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Plot { args },
                        start.merge(self.prev_span()),
                    ));
                }
                _ => {}
            },
            _ => {}
        }

        let expr = self.parse_expr();
        Some(self.finish_expr_stmt(expr, start))
    }
}
