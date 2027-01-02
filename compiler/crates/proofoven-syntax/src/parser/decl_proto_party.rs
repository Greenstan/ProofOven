use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    /// Parses a party action block after `Party:`. Supports:
    /// - `L:\n  stmt1\n  stmt2`
    /// - `L: stmt1; stmt2`
    /// - `L: stmt1\n   stmt2` (continuation indented under `stmt1`)
    /// - `L: { stmt1; stmt2 }`
    pub(super) fn parse_party_block_after_colon(&mut self) -> Vec<Spanned<Stmt>> {
        self.expect(TokenKind::Colon, "':'");
        if self.check(&TokenKind::LBrace) {
            return self.parse_braced_stmt_block();
        }
        let mut stmts = Vec::new();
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
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
            return stmts;
        }
        // Inline first line statements separated by `;`.
        while !self.at_line_end() && !self.nesting_limit_hit {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(s) = self.parse_stmt() {
                stmts.push(s);
            }
            if !self.finish_inline_stmt(errs_before, false) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        // Optional indented continuation lines aligned under the first statement.
        if matches!(self.peek().kind, TokenKind::Newline)
            && matches!(self.peek_at(1).kind, TokenKind::Indent)
        {
            self.advance(); // Newline
            self.advance(); // Indent
            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(s) = self.parse_stmt() {
                    stmts.push(s);
                    self.require_stmt_terminator(errs_before);
                } else {
                    self.eat_stmt_end();
                }
                if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        }
        stmts
    }

    pub(super) fn try_parse_on_handler(
        &mut self,
    ) -> Option<(String, Vec<Spanned<Expr>>, Option<Spanned<Expr>>, Vec<Spanned<Stmt>>)> {
        // Only treat `on` as handler if followed by trigger name (`Ident` or `recv`) and `(` or ident.
        let next_is_trigger = matches!(
            self.peek_at(1).kind,
            TokenKind::Ident(_) | TokenKind::Recv
        );
        if !next_is_trigger {
            return None;
        }
        self.advance(); // 'on'
        let trigger_tok = self.advance();
        let trigger_span = trigger_tok.span;
        let trigger = match trigger_tok.kind {
            TokenKind::Ident(s) => s,
            TokenKind::Recv => "recv".to_string(),
            _ => unreachable!(),
        };
        const VALID_HANDLER_TRIGGERS: &[&str] = &[
            "input",
            "recv",
            "corrupt",
            "heal",
            "query",
            "corrupt_msg",
            "leakage",
        ];
        if !VALID_HANDLER_TRIGGERS.contains(&trigger.as_str()) {
            self.error_at(
                trigger_span,
                format!(
                    "unknown handler trigger `{trigger}` (expected one of: {})",
                    VALID_HANDLER_TRIGGERS.join(", ")
                ),
                Some("Use a supported `on <trigger>(...)` handler trigger.".to_string()),
            );
        }
        // Support `on query H(r, C_r):` as well as `on input(S, InitSet(Y)):`
        let mut args = Vec::new();
        if self.check_ident_or_lparen_on_trigger() {
            if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::LParen) {
                let callee_tok = self.advance();
                let callee_name = match callee_tok.kind {
                    TokenKind::Ident(s) => s,
                    _ => unreachable!(),
                };
                self.advance(); // '('
                let (_, inner_args) = self.parse_call_args_inner();
                let end = self
                    .expect(TokenKind::RParen, "')'")
                    .map(|t| t.span)
                    .unwrap_or_else(|| self.prev_span());
                let call = Expr::Call {
                    callee: Box::new(Spanned::new(Expr::Ident(callee_name), callee_tok.span)),
                    using: Vec::new(),
                    args: inner_args,
                };
                args.push(Spanned::new(call, callee_tok.span.merge(end)));
            } else if self.eat(&TokenKind::LParen).is_some() {
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    args.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
            }
        }
        let guard = if self.eat_kw("when").is_some() || self.eat(&TokenKind::If).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let errs_before = self.errors.len();
        let body = self.parse_stmt_block();
        if body.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                trigger_span.merge(self.prev_span()),
                format!("`on {trigger}` handler body cannot be empty"),
                Some(format!("Add at least one statement inside the `on {trigger}` handler body.")),
            );
        }
        Some((trigger, args, guard, body))
    }

    /// Contextually parses `cohort <Name>(<size> [, threshold: <thresh>])`
    /// or `cohort <Name>(size: <size>, threshold: <thresh>)` or `cohort <Name>[<size>]`
    /// into a dedicated [`CohortDecl`] AST node.
    /// Leaves `cohort` usable as a normal variable/parameter identifier everywhere else.
    pub(super) fn try_parse_cohort_decl(&mut self, start: Span) -> Option<Spanned<CohortDecl>> {
        if !self.check_kw("cohort")
            || !self.is_ident_at(1)
            || !matches!(self.peek_at(2).kind, TokenKind::LParen | TokenKind::LBracket)
        {
            return None;
        }
        self.advance(); // 'cohort'
        let name_tok = self.expect_ident("cohort name")?;
        let name = name_tok.node;

        let is_bracket = self.eat(&TokenKind::LBracket).is_some();
        if !is_bracket {
            self.expect(TokenKind::LParen, "'('");
        }
        let close_tok = if is_bracket {
            TokenKind::RBracket
        } else {
            TokenKind::RParen
        };
        let close_desc = if is_bracket { "']'" } else { "')'" };

        let mut size_expr: Option<Spanned<Expr>> = None;
        let mut threshold_expr: Option<Spanned<Expr>> = None;

        while !self.check(&close_tok) && !self.is_eof() {
            if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::Colon) {
                let label = match self.advance().kind {
                    TokenKind::Ident(s) => s,
                    _ => unreachable!(),
                };
                self.advance(); // ':'
                let val = self.parse_expr();
                match label.as_str() {
                    "size" | "n" => size_expr = Some(val),
                    "threshold" | "t" => threshold_expr = Some(val),
                    other => {
                        self.error_at(
                            val.span,
                            format!("unknown cohort parameter '{other}'"),
                            Some("expected 'size:' or 'threshold:'".to_string()),
                        );
                    }
                }
            } else {
                let val = self.parse_expr();
                if size_expr.is_none() {
                    size_expr = Some(val);
                } else if threshold_expr.is_none() {
                    threshold_expr = Some(val);
                } else {
                    self.error_at(
                        val.span,
                        "unexpected extra argument in cohort declaration".to_string(),
                        Some("cohort takes size and optional threshold".to_string()),
                    );
                }
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(close_tok, close_desc);

        let size = match size_expr {
            Some(s) => s,
            None => {
                let sp = self.prev_span();
                self.error_at(
                    sp,
                    "cohort declaration requires a size expression".to_string(),
                    Some("e.g., cohort Validators(n, threshold: t) or cohort Committee[5]".to_string()),
                );
                Spanned::new(Expr::Int(0), sp)
            }
        };

        Some(Spanned::new(
            CohortDecl {
                name,
                size,
                threshold: threshold_expr,
            },
            start.merge(self.prev_span()),
        ))
    }

    /// Contextually parses `on_heal(<party_args>) [if <guard> | when <guard>]: <body>`
    /// (and parameterless `on_heal [if <guard>]: <body>`), leaving `on_heal` usable
    /// as a normal variable, parameter, or call identifier everywhere else.
    pub(super) fn try_parse_on_heal_handler(
        &mut self,
    ) -> Option<(Vec<Spanned<Expr>>, Option<Spanned<Expr>>, Vec<Spanned<Stmt>>)> {
        if !self.check_kw("on_heal") {
            return None;
        }
        // Look ahead past optional `(...)` to verify this is a handler header (`:`, `{`, `if`, `when`),
        // NOT a normal function call `on_heal(x)` or assignment `on_heal = ...`.
        let after_args = if matches!(self.peek_at(1).kind, TokenKind::LParen) {
            let mut offset = 2usize;
            let mut depth = 1usize;
            while depth > 0 {
                match self.peek_at(offset).kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    TokenKind::Eof => return None,
                    _ => {}
                }
                offset += 1;
            }
            offset
        } else {
            1
        };
        let is_handler_suffix = matches!(
            &self.peek_at(after_args).kind,
            TokenKind::Colon | TokenKind::LBrace | TokenKind::If
        ) || matches!(&self.peek_at(after_args).kind, TokenKind::Ident(s) if s == "when");
        if !is_handler_suffix {
            return None;
        }

        self.advance(); // 'on_heal'
        let mut args = Vec::new();
        if self.eat(&TokenKind::LParen).is_some() {
            while !self.check(&TokenKind::RParen) && !self.is_eof() {
                args.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen, "')'");
        }
        let guard = if self.eat_kw("when").is_some() || self.eat(&TokenKind::If).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some((args, guard, body))
    }

    fn check_ident_or_lparen_on_trigger(&self) -> bool {
        self.check(&TokenKind::LParen)
            || (self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::LParen))
    }

    pub(super) fn parse_non_empty_state_block(&mut self, start: Span) -> Vec<(String, Spanned<Expr>)> {
        let errs_before = self.errors.len();
        let inits = self.parse_field_init_list();
        if inits.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                start.merge(self.prev_span()),
                "`state:` block cannot be empty".to_string(),
                Some(
                    "Declare at least one state field initialization (e.g. `state: x = 0`)."
                        .to_string(),
                ),
            );
        }
        inits
    }

    fn parse_field_init_list(&mut self) -> Vec<(String, Spanned<Expr>)> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(k) = self.expect_ident("state field name") {
                        self.expect(TokenKind::Eq, "'='");
                        let v = self.parse_expr();
                        out.push((k.node, v));
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.is_eof() {
                        let tok = self.advance();
                        if self.errors.len() == errs_before {
                            self.error_at(
                                tok.span,
                                format!("unexpected token {}", tok.kind.describe()),
                                None,
                            );
                        }
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
            return out;
        }
        while !self.at_line_end() && !self.nesting_limit_hit {
            if let Some(k) = self.expect_ident("state field name") {
                self.expect(TokenKind::Eq, "'='");
                let v = self.parse_expr();
                out.push((k.node, v));
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        out
    }
}
