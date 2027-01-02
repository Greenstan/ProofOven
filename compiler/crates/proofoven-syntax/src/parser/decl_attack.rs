use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_attack_block_structured(
        &mut self,
        attack_name: &str,
    ) -> (Vec<AttackHandler>, Vec<Spanned<Stmt>>) {
        let mut handlers = Vec::new();
        let mut body = Vec::new();
        let parse_one = |p: &mut Parser<'_>,
                             handlers: &mut Vec<AttackHandler>,
                             body: &mut Vec<Spanned<Stmt>>| {
            if p.check_kw("on") && p.is_ident_at(1) {
                let hstart = p.peek().span;
                p.advance(); // 'on'
                let trigger_tok = p.advance();
                let trigger = match trigger_tok.kind {
                    TokenKind::Ident(s) => s,
                    TokenKind::Recv => "recv".to_string(),
                    _ => String::new(),
                };
                let args = if p.eat(&TokenKind::LParen).is_some() {
                    let (_, a) = p.parse_call_args_inner();
                    p.expect(TokenKind::RParen, "')'");
                    a
                } else {
                    Vec::new()
                };
                let capture = if p.eat_kw("as").is_some() {
                    p.expect_ident("capture name").map(|s| s.node)
                } else {
                    None
                };
                let hbody = p.parse_attack_action_block();
                if trigger != "msg" && trigger != "deliver" {
                    p.error_at(
                        trigger_tok.span,
                        format!(
                            "unsupported attack handler trigger `{trigger}` in attack `{attack_name}` (expected `msg` or `deliver`)"
                        ),
                        Some("Use `on msg(from = A, round = r) as cap:` or `on deliver as cap:`.".to_string()),
                    );
                }
                handlers.push(AttackHandler {
                    trigger,
                    args,
                    capture,
                    body: hbody,
                });
                let _ = hstart;
            } else if p.check_kw("forward") || p.check_kw("drop") || p.check_kw("inject") {
                if let Some(stmt) = p.parse_attack_stmt_compat() {
                    body.push(stmt);
                }
            } else if let Some(stmt) = p.parse_stmt() {
                body.push(stmt);
            }
        };
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return (handlers, body);
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return (handlers, body);
        }
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        (handlers, body)
    }

    fn parse_attack_action_block(&mut self) -> Vec<AttackAction> {
        let mut actions = Vec::new();
        let parse_one = |p: &mut Parser<'_>, actions: &mut Vec<AttackAction>| {
            if p.check_kw("forward") {
                p.advance();
                let value = p.parse_expr();
                actions.push(AttackAction::Forward { value });
            } else if p.check_kw("drop") {
                p.advance();
                let value = p.parse_expr();
                actions.push(AttackAction::Drop { value });
            } else if p.check_kw("inject") {
                p.advance();
                let value = p.parse_expr();
                let mut args = Vec::new();
                if p.eat_kw("into").is_some() {
                    if p.eat(&TokenKind::LParen).is_some() {
                        let (_, extra) = p.parse_call_args_inner();
                        p.expect(TokenKind::RParen, "')'");
                        args.extend(extra);
                    } else {
                        args.push(CallArg {
                            name: Some("to".to_string()),
                            value: p.parse_expr(),
                        });
                    }
                }
                actions.push(AttackAction::Inject { value, args });
            } else if let Some(stmt) = p.parse_stmt() {
                actions.push(AttackAction::Stmt(stmt));
            }
        };
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_one(self, &mut actions);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return actions;
        }
        if self.eat(&TokenKind::Colon).is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    parse_one(self, &mut actions);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
                return actions;
            }
            let before = self.pos;
            parse_one(self, &mut actions);
            if self.pos == before {
                self.advance();
            }
            return actions;
        }
        actions
    }

    /// Backwards-compatible encoding of top-level attack actions into generic call statements.
    fn parse_attack_stmt_compat(&mut self) -> Option<Spanned<Stmt>> {
        let start = self.peek().span;
        if self.check_kw("forward") {
            let ftok = self.advance();
            let val = self.parse_expr();
            let sp = ftok.span.merge(val.span);
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("forward".to_string()), ftok.span)),
                        using: Vec::new(),
                        args: vec![CallArg { name: None, value: val }],
                    },
                    sp,
                )),
                sp,
            ));
        }
        if self.check_kw("drop") {
            let dtok = self.advance();
            let val = self.parse_expr();
            let sp = dtok.span.merge(val.span);
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("drop".to_string()), dtok.span)),
                        using: Vec::new(),
                        args: vec![CallArg { name: None, value: val }],
                    },
                    sp,
                )),
                sp,
            ));
        }
        if self.check_kw("inject") {
            let itok = self.advance();
            let cap = self.parse_expr();
            let mut args = vec![CallArg { name: None, value: cap }];
            if self.eat_kw("into").is_some() {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, extra) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    args.extend(extra);
                } else {
                    args.push(CallArg {
                        name: Some("into".to_string()),
                        value: self.parse_expr(),
                    });
                }
            }
            let sp = itok.span.merge(self.prev_span());
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("inject".to_string()), itok.span)),
                        using: Vec::new(),
                        args,
                    },
                    sp,
                )),
                sp,
            ));
        }
        let _ = start;
        self.parse_stmt()
    }

    pub(super) fn parse_detector_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'detector'
        let name = self.expect_ident("detector name")?.node;
        let ir_layer = if self.eat_kw("on").is_some() {
            self.expect_ident("IR layer")?.node
        } else {
            String::new()
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Detector {
                attrs,
                name,
                ir_layer,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_attack_model_decl(
        &mut self,
        attrs: Vec<Attr>,
        start: Span,
    ) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'attack_model'
        let name = self.expect_ident("attack_model name")?.node;
        let ir_layer = if self.eat_kw("on").is_some() {
            self.expect_ident("IR layer")?.node
        } else {
            String::new()
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::AttackModel {
                attrs,
                name,
                ir_layer,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }
}
