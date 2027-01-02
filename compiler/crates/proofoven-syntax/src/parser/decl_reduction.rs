use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_reduction_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'reduction'
        let name = self.expect_ident("reduction name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let assumption = if self.eat(&TokenKind::For).is_some() {
            Some(self.parse_expr())
        } else {
            self.error_at(
                start.merge(self.prev_span()),
                format!("reduction `{name}` requires a `for <Assumption>` clause"),
                Some(format!("Write `reduction {name}(...) for <Assumption>:`")),
            );
            None
        };
        let (body, methods) = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_reduction_body()
        } else {
            (Vec::new(), Vec::new())
        };
        Some(Spanned::new(
            TopDecl::Reduction {
                attrs,
                name,
                params,
                assumption,
                body,
                methods,
            },
            start.merge(self.prev_span()),
        ))
    }

    /// Parses either a classic flat statement body (`reduction Red(ch) for DDH(G): ...`)
    /// or a Spec 15 method-style body (`reduction R(A) for DDH(G): distinguish(X, Y, Z): ...`).
    fn parse_reduction_body(&mut self) -> (Vec<Spanned<Stmt>>, Vec<Spanned<TopDecl>>) {
        let looks_like_method_body = {
            let offset = if self.check(&TokenKind::Colon) {
                if matches!(self.peek_at(1).kind, TokenKind::Newline)
                    && matches!(self.peek_at(2).kind, TokenKind::Indent)
                {
                    3
                } else {
                    1
                }
            } else {
                // `{`
                1
            };
            self.looks_like_reduction_method_at(offset)
        };

        if !looks_like_method_body {
            return (self.parse_stmt_block(), Vec::new());
        }

        let mut methods = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(m) = self.parse_reduction_method() {
                    methods.push(m);
                }
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return (Vec::new(), methods);
        }

        self.eat(&TokenKind::Colon);
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(m) = self.parse_reduction_method() {
                    methods.push(m);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else if !self.at_line_end() {
            if let Some(m) = self.parse_reduction_method() {
                methods.push(m);
            }
        }
        (Vec::new(), methods)
    }

    fn looks_like_reduction_method_at(&self, mut idx: usize) -> bool {
        while matches!(self.peek_at(idx).kind, TokenKind::At) {
            idx += 1;
            if matches!(self.peek_at(idx).kind, TokenKind::Ident(_)) {
                idx += 1;
            }
            if matches!(self.peek_at(idx).kind, TokenKind::LParen) {
                let mut depth = 1usize;
                idx += 1;
                while depth > 0 && !matches!(self.peek_at(idx).kind, TokenKind::Eof) {
                    match self.peek_at(idx).kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => depth -= 1,
                        _ => {}
                    }
                    idx += 1;
                }
            }
            while matches!(self.peek_at(idx).kind, TokenKind::Newline) {
                idx += 1;
            }
        }
        if matches!(self.peek_at(idx).kind, TokenKind::Fn) {
            return true;
        }
        if !matches!(self.peek_at(idx).kind, TokenKind::Ident(_)) {
            return false;
        }
        if !matches!(self.peek_at(idx + 1).kind, TokenKind::LParen) {
            return false;
        }
        let mut depth = 1usize;
        let mut j = idx + 2;
        while depth > 0 && !matches!(self.peek_at(j).kind, TokenKind::Eof) {
            match self.peek_at(j).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            j += 1;
        }
        if depth != 0 {
            return false;
        }
        matches!(
            self.peek_at(j).kind,
            TokenKind::Colon | TokenKind::LBrace | TokenKind::Arrow
        )
    }

    fn parse_reduction_method(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if self.check(&TokenKind::Fn) {
            return self.parse_fn_decl(attrs, start);
        }
        let name = self.expect_ident("reduction method name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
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
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                cost: None,
                decreases: None,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_functionality_decl(
        &mut self,
        attrs: Vec<Attr>,
        start: Span,
    ) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'functionality'
        let name = self.expect_ident("functionality name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };

        let mut parties = Vec::new();
        let mut state = Vec::new();
        let mut leakage = Vec::new();
        let mut body = Vec::new();
        let prev_cohorts = std::mem::take(&mut self.pending_cohorts);

        let parse_item = |p: &mut Parser<'_>,
                          parties: &mut Vec<String>,
                          state: &mut Vec<(String, Spanned<Expr>)>,
                          leakage: &mut Vec<(String, Option<TypeExpr>)>,
                          body: &mut Vec<Spanned<ProtoStmt>>| {
            if p.check_kw("parties") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                p.parse_party_ident_list(parties);
            } else if p.check_kw("state") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let state_start = p.peek().span;
                p.advance();
                p.advance();
                state.extend(p.parse_non_empty_state_block(state_start));
            } else if p.check_kw("leakage") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                while !p.at_line_end() {
                    if let Some(id) = p.expect_ident("leakage name") {
                        let ty = if p.eat(&TokenKind::Colon).is_some() {
                            Some(p.parse_type())
                        } else {
                            None
                        };
                        leakage.push((id.node, ty));
                    } else {
                        break;
                    }
                    if p.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
            } else if let Some(ps) = p.parse_proto_stmt() {
                if let ProtoStmt::OnHandler { trigger, .. } = &ps.node {
                    if matches!(
                        trigger.as_str(),
                        "input" | "recv" | "corrupt" | "heal" | "query" | "corrupt_msg" | "leakage"
                    ) {
                        body.push(ps);
                    } else {
                        p.error_at(
                            ps.span,
                            format!("unsupported handler trigger `{trigger}` in functionality body"),
                            Some("Use `on input`, `on recv`, `on query`, `on corrupt`, or `on heal`.".to_string()),
                        );
                    }
                } else {
                    p.error_at(
                        ps.span,
                        "unexpected statement or party block in functionality body".to_string(),
                        Some("Functionalities support `parties:`, `state:`, `leakage:`, `cohort`, and `on input`/`on recv` handlers; check clause spelling.".to_string()),
                    );
                }
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_item(self, &mut parties, &mut state, &mut leakage, &mut body);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    parse_item(self, &mut parties, &mut state, &mut leakage, &mut body);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }

        let cohorts = std::mem::replace(&mut self.pending_cohorts, prev_cohorts);
        Some(Spanned::new(
            TopDecl::Functionality {
                attrs,
                name,
                params,
                parties,
                state,
                leakage,
                body,
                cohorts,
            },
            start.merge(self.prev_span()),
        ))
    }
}
