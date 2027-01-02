use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_optional_abort_msg(&mut self) -> Option<String> {
        if self.eat(&TokenKind::LParen).is_some() {
            let msg = match self.peek().kind.clone() {
                TokenKind::Str(s) => {
                    self.advance();
                    Some(s)
                }
                TokenKind::RParen => None,
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!(
                            "abort message must be a string literal, found {}",
                            tok.kind.describe()
                        ),
                        Some("Use `abort(\"message\")` or `abort()`.".to_string()),
                    );
                    let _ = self.parse_expr();
                    None
                }
            };
            self.expect(TokenKind::RParen, "')'");
            msg
        } else {
            None
        }
    }

    pub(super) fn parse_if_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'if'
        let cond = self.parse_expr();
        if self.eat(&TokenKind::Then).is_some() {
            let then_expr = self.parse_expr();
            let then_sp = then_expr.span;
            let else_branch = if self.eat(&TokenKind::Else).is_some() {
                let else_expr = self.parse_expr();
                let esp = else_expr.span;
                Some(vec![Spanned::new(Stmt::Expr(else_expr), esp)])
            } else {
                None
            };
            return Spanned::new(
                Stmt::If {
                    cond,
                    then_branch: vec![Spanned::new(Stmt::Expr(then_expr), then_sp)],
                    else_branch,
                },
                start.merge(self.prev_span()),
            );
        }

        let then_branch = self.parse_stmt_block();
        let has_else = self.check(&TokenKind::Else)
            || (matches!(self.peek().kind, TokenKind::Newline)
                && matches!(self.peek_at(1).kind, TokenKind::Else));
        let else_branch = if has_else {
            self.eat(&TokenKind::Newline);
            self.advance(); // 'else'
            if self.check(&TokenKind::If) {
                // Route `else if` through `parse_stmt` so deeply chained `else if`s hit
                // `E_SYN_NESTING_LIMIT` instead of overflowing the stack (R2-SEC-06).
                self.parse_stmt().map(|s| vec![s])
            } else {
                Some(self.parse_stmt_block())
            }
        } else {
            None
        };
        Spanned::new(
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            },
            start.merge(self.prev_span()),
        )
    }

    pub(super) fn parse_for_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'for'
        let var = self.parse_pattern();
        self.expect(TokenKind::In, "'in'");
        let iter = self.parse_expr();
        let body = self.parse_stmt_block();
        Spanned::new(
            Stmt::For { var, iter, body },
            start.merge(self.prev_span()),
        )
    }

    pub(super) fn parse_while_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'while'
        let cond = self.parse_expr();
        let mut expected_iters = None;
        if self.eat(&TokenKind::At).is_some() {
            if self.eat_kw("expected_iters").is_some() && self.eat(&TokenKind::LParen).is_some() {
                expected_iters = Some(self.parse_expr());
                self.expect(TokenKind::RParen, "')'");
            }
        } else if matches!(self.peek().kind, TokenKind::LParen)
            && matches!(self.peek_at(1).kind, TokenKind::At)
        {
            self.advance(); // '('
            self.advance(); // '@'
            if self.eat_kw("expected_iters").is_some() && self.eat(&TokenKind::LParen).is_some() {
                expected_iters = Some(self.parse_expr());
                self.expect(TokenKind::RParen, "')'");
            }
            self.expect(TokenKind::RParen, "')'");
        }
        let body = self.parse_stmt_block();
        Spanned::new(
            Stmt::While {
                cond,
                expected_iters,
                body,
            },
            start.merge(self.prev_span()),
        )
    }

    pub(super) fn parse_match_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'match'
        let scrutinee = self.parse_expr();
        let mut arms = Vec::new();

        let parse_arm = |p: &mut Parser<'_>| -> (Pattern, Vec<Spanned<Stmt>>) {
            let pat = p.parse_pattern();
            let body = if p.eat(&TokenKind::FatArrow).is_some() {
                if p.check(&TokenKind::LBrace) && p.looks_like_braced_stmt_block() {
                    p.parse_braced_stmt_block()
                } else {
                    let e = p.parse_expr();
                    let sp = e.span;
                    vec![Spanned::new(Stmt::Expr(e), sp)]
                }
            } else {
                p.parse_stmt_block()
            };
            (pat, body)
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                arms.push(parse_arm(self));
                if self.eat(&TokenKind::Comma).is_none() {
                    self.eat(&TokenKind::Semicolon);
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    arms.push(parse_arm(self));
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        Spanned::new(
            Stmt::Match { scrutinee, arms },
            start.merge(self.prev_span()),
        )
    }

    pub(super) fn parse_time_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'time'
        self.advance(); // '('
        let expr = self.parse_expr();
        let mut iters = None;
        let mut device = None;
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RParen) {
                break;
            }
            let arg = self.parse_single_call_arg();
            match arg.name.as_deref() {
                Some("iters") => iters = Some(arg.value),
                Some("device") => {
                    device = Some(match arg.value.node {
                        Expr::Ident(s) => s,
                        Expr::Str(s) => s,
                        _ => self.slice_tokens_text(arg.value.span.start, arg.value.span.end),
                    });
                }
                _ => {}
            }
        }
        self.expect(TokenKind::RParen, "')'");
        Spanned::new(
            Stmt::Time {
                expr,
                iters,
                device,
            },
            start.merge(self.prev_span()),
        )
    }

    pub(super) fn parse_bigo_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        let kw_tok = self.advance(); // 'bigo' or 'big_o'
        self.advance(); // '('
        if self.check(&TokenKind::RParen) {
            let close_span = self.advance().span;
            let name = match kw_tok.kind {
                TokenKind::Ident(s) => s,
                _ => "big_o".to_string(),
            };
            self.error_at(
                kw_tok.span.merge(close_span),
                format!("`{name}()` requires a target expression"),
                Some(format!("Write `{name}(f, vary = (n: 1..16))`.")),
            );
            return Spanned::new(
                Stmt::BigO {
                    target: Spanned::new(Expr::Ident("<error>".to_string()), kw_tok.span),
                    vary: Vec::new(),
                },
                start.merge(close_span),
            );
        }
        let target = self.parse_expr();
        let mut vary = Vec::new();
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RParen) {
                break;
            }
            if self.check_kw("vary") && matches!(self.peek_at(1).kind, TokenKind::Eq) {
                self.advance(); // 'vary'
                self.advance(); // '='
                if self.eat(&TokenKind::LParen).is_some() {
                    while !self.check(&TokenKind::RParen)
                        && !self.is_eof()
                        && !self.nesting_limit_hit
                    {
                        if let Some(vname) = self.expect_ident("vary parameter") {
                            self.expect(TokenKind::Colon, "':'");
                            let range = self.parse_expr();
                            vary.push((vname.node, range));
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                }
            } else {
                let arg = self.parse_single_call_arg();
                if let Some(n) = arg.name {
                    vary.push((n, arg.value));
                }
            }
        }
        self.expect(TokenKind::RParen, "')'");
        Spanned::new(
            Stmt::BigO { target, vary },
            start.merge(self.prev_span()),
        )
    }
}
