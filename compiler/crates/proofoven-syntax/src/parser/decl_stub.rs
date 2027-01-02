use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_stub_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'stub'
        let name = self.expect_ident("stub name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ty = if self.check(&TokenKind::Colon) && !matches!(self.peek_at(1).kind, TokenKind::Newline) {
            self.advance();
            Some(self.parse_type())
        } else {
            None
        };
        let as_ideal = if self.eat_kw("as").is_some() {
            let expr = self.parse_expr();
            Some(Spanned::new(
                StubIdealModel::from_expr(&expr.node),
                expr.span,
            ))
        } else {
            None
        };
        let mut constraints = StubConstraints::default();
        let mut body = Vec::new();
        if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_stub_block(&mut constraints, &mut body);
        }
        Some(Spanned::new(
            TopDecl::Stub {
                attrs,
                name,
                params,
                ty,
                as_ideal,
                constraints,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_stub_block(
        &mut self,
        constraints: &mut StubConstraints,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            self.skip_layout();
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                self.parse_stub_entry(constraints, body);
                while matches!(
                    self.peek().kind,
                    TokenKind::Semicolon | TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    self.parse_stub_entry(constraints, body);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                self.parse_stub_entry(constraints, body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }

    fn parse_stub_entry(
        &mut self,
        constraints: &mut StubConstraints,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        // `law <name>(args...): <expr>` (or `law <name>: <expr>`)
        if self.check_kw("law") && self.is_ident_at(1) {
            let law_start = self.advance().span;
            let Some(name_tok) = self.expect_ident("law name") else {
                return;
            };
            let params = if self.check(&TokenKind::LParen) {
                self.parse_param_list()
            } else {
                Vec::new()
            };
            self.expect(TokenKind::Colon, "':' after law header");
            let expr = self.parse_expr();
            let span = law_start.merge(expr.span);
            constraints.laws.push(StubLaw {
                name: name_tok.node,
                params,
                expr,
                span,
            });
            return;
        }

        // Constraint clauses: `properties:`, `view:`, `forbid:`, `threat:`, `min_bits:`
        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            if matches!(self.peek_at(1).kind, TokenKind::Colon) {
                match kw.as_str() {
                    "properties" => {
                        self.advance();
                        self.advance();
                        constraints.properties.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "view" => {
                        self.advance();
                        self.advance();
                        constraints.view.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "forbid" => {
                        self.advance();
                        self.advance();
                        constraints.forbid.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "threat" => {
                        self.advance();
                        self.advance();
                        let t_start = self.peek().span;
                        let text = self.consume_stub_threat_text();
                        let t_span = t_start.merge(self.prev_span());
                        constraints.threat = Some(Spanned::new(text, t_span));
                        return;
                    }
                    "min_bits" => {
                        self.advance();
                        self.advance();
                        let mb = self.parse_stub_min_bits();
                        constraints.min_bits = Some(mb);
                        return;
                    }
                    _ => {}
                }
            }
        }

        if let Some(stmt) = self.parse_stmt() {
            body.push(stmt);
        }
    }

    fn parse_stub_tag_list(&mut self) -> Vec<Spanned<String>> {
        let mut tags = Vec::new();
        if self.eat(&TokenKind::LBracket).is_some() {
            while !self.check(&TokenKind::RBracket) && !self.is_eof() {
                self.skip_layout();
                if self.check(&TokenKind::RBracket) {
                    break;
                }
                if let Some(tag) = self.parse_stub_tag_item() {
                    tags.push(tag);
                } else {
                    let tok = self.advance();
                    self.error_at(
                        tok.span,
                        format!("expected capability tag, found {}", tok.kind.describe()),
                        None,
                    );
                    break;
                }
                self.skip_layout();
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RBracket, "']'");
        } else if let Some(tag) = self.parse_stub_tag_item() {
            tags.push(tag);
        }
        tags
    }

    fn parse_stub_tag_item(&mut self) -> Option<Spanned<String>> {
        match self.peek().kind.clone() {
            TokenKind::Str(s) => {
                let tok = self.advance();
                Some(Spanned::new(s, tok.span))
            }
            _ => {
                let first = self.eat_field_name()?;
                let mut text = first.node;
                let mut span = first.span;
                while self.eat(&TokenKind::Dot).is_some() {
                    if let Some(seg) = self.eat_field_name() {
                        text.push('.');
                        text.push_str(&seg.node);
                        span = span.merge(seg.span);
                    } else {
                        break;
                    }
                }
                Some(Spanned::new(text, span))
            }
        }
    }

    fn parse_stub_min_bits(&mut self) -> StubMinBits {
        let mut mb = StubMinBits::default();
        // Single integer shorthand: `min_bits: 128`
        if let TokenKind::Int { raw, .. } = self.peek().kind.clone() {
            let tok = self.advance();
            match raw.replace('_', "").parse::<u16>() {
                Ok(v) => mb.classical = Some(v),
                Err(_) => self.error_at(tok.span, format!("invalid min_bits integer '{raw}'"), None),
            }
            return mb;
        }
        // Labeled form: `min_bits: classical 128, quantum 128` (optional `:` after label)
        loop {
            if self.at_line_end() {
                break;
            }
            let Some(label) = self.expect_ident("'classical' or 'quantum'") else {
                break;
            };
            self.eat(&TokenKind::Colon);
            match self.peek().kind.clone() {
                TokenKind::Int { raw, .. } => {
                    let tok = self.advance();
                    let val = match raw.replace('_', "").parse::<u16>() {
                        Ok(v) => v,
                        Err(_) => {
                            self.error_at(tok.span, format!("invalid bit strength '{raw}'"), None);
                            0
                        }
                    };
                    match label.node.as_str() {
                        "classical" => mb.classical = Some(val),
                        "quantum" | "pq" => mb.quantum = Some(val),
                        other => self.error_at(
                            label.span,
                            format!("unknown min_bits qualifier '{other}'"),
                            Some("expected 'classical' or 'quantum'".to_string()),
                        ),
                    }
                }
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected integer bit strength after '{}', found {}", label.node, tok.kind.describe()),
                        None,
                    );
                    break;
                }
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        mb
    }

    fn is_stub_clause_start(&self) -> bool {
        if self.check_kw("law") && self.is_ident_at(1) {
            return true;
        }
        if let TokenKind::Ident(kw) = &self.peek().kind {
            if matches!(self.peek_at(1).kind, TokenKind::Colon)
                && matches!(
                    kw.as_str(),
                    "properties" | "view" | "forbid" | "threat" | "min_bits"
                )
            {
                return true;
            }
        }
        false
    }

    fn consume_stub_threat_text(&mut self) -> String {
        let start_byte = self.peek().span.start;
        let mut end_byte = start_byte;
        let mut paren_depth: usize = 0;
        while !self.at_line_end() {
            if paren_depth == 0 {
                if self.check(&TokenKind::LBrace) || self.is_stub_clause_start() {
                    break;
                }
            }
            match self.peek().kind {
                TokenKind::LParen | TokenKind::LBracket => paren_depth += 1,
                TokenKind::RParen | TokenKind::RBracket => {
                    paren_depth = paren_depth.saturating_sub(1);
                }
                _ => {}
            }
            let tok = self.advance();
            end_byte = tok.span.end;
        }
        self.slice_tokens_text(start_byte, end_byte)
    }

    pub(super) fn parse_oracle_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'oracle'
        let name = self.expect_ident("oracle name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ty = if self.check(&TokenKind::Colon) && !matches!(self.peek_at(1).kind, TokenKind::Newline) {
            self.advance();
            Some(self.parse_type())
        } else {
            None
        };
        let body = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_stmt_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Oracle {
                attrs,
                name,
                params,
                ty,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_assumption_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'assumption'
        let name = self.expect_ident("assumption name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut body = Vec::new();
        let mut games = Vec::new();
        if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_assumption_body(&mut body, &mut games);
        }
        Some(Spanned::new(
            TopDecl::Assumption {
                attrs,
                name,
                params,
                body,
                games,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_assumption_body(
        &mut self,
        body: &mut Vec<Spanned<Stmt>>,
        games: &mut Vec<Spanned<TopDecl>>,
    ) {
        let parse_one = |p: &mut Parser<'_>,
                         body: &mut Vec<Spanned<Stmt>>,
                         games: &mut Vec<Spanned<TopDecl>>| {
            let item_start = p.peek().span;
            if p.check_kw("game") && p.is_ident_at(1) {
                if let Some(g) = p.parse_game_decl(Vec::new(), item_start) {
                    games.push(g);
                }
                return;
            }
            if let Some(s) = p.parse_stmt() {
                body.push(s);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, body, games);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return;
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    parse_one(self, body, games);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, body, games);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }
}
