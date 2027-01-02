use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_zk_tx_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'zk_tx' or 'contract'
        let name = self.expect_ident("zk_tx/contract name")?.node;
        let public_params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };

        let mut private_params = Vec::new();
        let mut state = Vec::new();
        let mut requires = Vec::new();

        let parse_section = |p: &mut Parser<'_>,
                             private_params: &mut Vec<Param>,
                             state: &mut Vec<(String, Spanned<Expr>)>,
                             requires: &mut Vec<Spanned<Stmt>>| {
            if p.check_kw("private") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.check(&TokenKind::LParen) {
                    private_params.extend(p.parse_param_list());
                } else {
                    private_params.extend(p.parse_unparen_param_list());
                }
            } else if p.check_kw("state") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let state_start = p.peek().span;
                p.advance();
                p.advance();
                state.extend(p.parse_non_empty_state_block(state_start));
            } else if p.check_kw("require")
                && matches!(p.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace)
            {
                p.advance();
                let req_stmts = p.parse_stmt_block();
                for stmt in req_stmts {
                    match stmt.node {
                        Stmt::Expr(_) => requires.push(stmt),
                        _ => p.error_at(
                            stmt.span,
                            format!(
                                "zk_tx `{name}` `require` accepts only Bool predicate expressions (no statements)"
                            ),
                            Some("Write a single Bool expression per constraint, e.g. `x == 1`.".to_string()),
                        ),
                    }
                }
            } else if let Some(s) = p.parse_stmt() {
                requires.push(s);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_section(self, &mut private_params, &mut state, &mut requires);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
        } else {
            self.eat(&TokenKind::Colon);
            self.eat(&TokenKind::Newline);
            let indented = self.eat(&TokenKind::Indent).is_some();
            if indented {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    parse_section(self, &mut private_params, &mut state, &mut requires);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            } else {
                while !self.nesting_limit_hit
                    && (self.check_kw("private")
                        || self.check_kw("state")
                        || self.check_kw("require"))
                {
                    let before = self.pos;
                    parse_section(self, &mut private_params, &mut state, &mut requires);
                    self.eat_stmt_end();
                    if self.pos == before {
                        break;
                    }
                }
            }
        }

        Some(Spanned::new(
            TopDecl::ZkTx {
                attrs,
                name,
                public_params,
                private_params,
                state,
                requires,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_game_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        if !self.enter_nesting(start, "game declaration") {
            return None;
        }
        let res = self.parse_game_decl_inner(attrs, start);
        self.leave_nesting();
        res
    }

    fn parse_game_decl_inner(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'game'
        let name = self.expect_ident("game name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        if self.eat(&TokenKind::Arrow).is_some() {
            let _ = self.parse_type();
        }
        let mut base = None;
        let mut patches = Vec::new();
        let mut body = Vec::new();
        if self.eat(&TokenKind::Eq).is_some() {
            let prev_with = self.stop_before_by;
            let _ = prev_with;
            base = Some(self.parse_game_base_expr());
            if self.eat_kw("with").is_some() {
                patches = self.parse_game_patch_block();
            }
        } else {
            self.parse_game_body(&mut patches, &mut body);
        }
        Some(Spanned::new(
            TopDecl::Game {
                attrs,
                name,
                params,
                base,
                patches,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_game_body(
        &mut self,
        patches: &mut Vec<Spanned<GamePatch>>,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        let parse_one = |p: &mut Parser<'_>,
                         patches: &mut Vec<Spanned<GamePatch>>,
                         body: &mut Vec<Spanned<Stmt>>| {
            let start = p.peek().span;
            if p.check_kw("on_heal") {
                if let Some((args, guard, hbody)) = p.try_parse_on_heal_handler() {
                    patches.push(Spanned::new(
                        GamePatch::OnHandler {
                            trigger: "heal".to_string(),
                            args,
                            guard,
                            body: hbody,
                        },
                        start.merge(p.prev_span()),
                    ));
                    return;
                }
            }
            if p.check_kw("on") {
                if let Some((trigger, args, guard, hbody)) = p.try_parse_on_handler() {
                    patches.push(Spanned::new(
                        GamePatch::OnHandler {
                            trigger,
                            args,
                            guard,
                            body: hbody,
                        },
                        start.merge(p.prev_span()),
                    ));
                    return;
                }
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
                parse_one(self, patches, body);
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
                    parse_one(self, patches, body);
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
                parse_one(self, patches, body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }

    fn parse_game_base_expr(&mut self) -> Spanned<Expr> {
        self.parse_expr()
    }

    fn parse_game_patch_block(&mut self) -> Vec<Spanned<GamePatch>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return items;
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return items;
        }
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        items
    }

    fn parse_game_patch_item(&mut self) -> Option<Spanned<GamePatch>> {
        let start = self.peek().span;
        if self.check_kw("replace") {
            self.advance();
            let prev = self.stop_before_by;
            self.stop_before_by = true;
            let target = self.parse_expr();
            self.stop_before_by = prev;
            self.eat_kw("by");
            let replacement = self.parse_expr();
            return Some(Spanned::new(
                GamePatch::Replace {
                    target,
                    replacement,
                },
                start.merge(self.prev_span()),
            ));
        }
        if self.check_kw("on_heal") {
            if let Some((args, guard, body)) = self.try_parse_on_heal_handler() {
                return Some(Spanned::new(
                    GamePatch::OnHandler {
                        trigger: "heal".to_string(),
                        args,
                        guard,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }
        }
        if self.check_kw("on") {
            if let Some((trigger, args, guard, body)) = self.try_parse_on_handler() {
                return Some(Spanned::new(
                    GamePatch::OnHandler {
                        trigger,
                        args,
                        guard,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }
        }
        let stmt = self.parse_stmt()?;
        let sp = stmt.span;
        Some(Spanned::new(GamePatch::Stmt(stmt.node), sp))
    }

    pub(super) fn parse_simulator_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'simulator'
        let name = self.expect_ident("simulator name")?.node;
        self.expect(TokenKind::For, "'for'");
        let for_proto = self.parse_expr();
        if !self.check_kw("realizing") {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!("expected 'realizing', found {}", tok.kind.describe()),
                None,
            );
        } else {
            self.advance();
        }
        let realizing = self.parse_expr();
        let mut synthesize = false;
        let mut body = Vec::new();
        if self.eat_kw("by").is_some() {
            if self.eat_kw("synthesize").is_some() {
                synthesize = true;
                if self.eat(&TokenKind::LParen).is_some() {
                    let _ = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                }
            }
        } else if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            body = self.parse_stmt_block();
        }
        Some(Spanned::new(
            TopDecl::Simulator {
                attrs,
                name,
                for_proto,
                realizing,
                synthesize,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }
}
