use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_proof_block(&mut self) -> Vec<Spanned<ProofItem>> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "proof block") {
            return Vec::new();
        }
        let items = self.parse_proof_block_inner();
        self.leave_nesting();
        items
    }

    fn parse_proof_block_inner(&mut self) -> Vec<Spanned<ProofItem>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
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
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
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
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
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

    fn parse_proof_item(&mut self) -> Option<Spanned<ProofItem>> {
        let start = self.peek().span;

        if self.check_kw("case") {
            self.advance();
            let kind_ident = self.expect_ident("case kind")?;
            let kind = match CaseKind::parse(&kind_ident.node) {
                Some(k) => k,
                None => {
                    self.error_at(
                        kind_ident.span,
                        format!(
                            "unknown case kind `{}` (expected `honest`, `corrupt`, `malicious`, or `sim`)",
                            kind_ident.node
                        ),
                        Some(
                            "Use a closed case kind: `case honest:`, `case corrupt(<party>):`, `case malicious(<party>):`, or `case sim(<party>):`."
                                .to_string(),
                        ),
                    );
                    CaseKind::Honest
                }
            };
            let mut parties = Vec::new();
            if self.eat(&TokenKind::LParen).is_some() {
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    if let Some(p) = self.expect_ident("party name") {
                        parties.push(p.node);
                    } else {
                        break;
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
            }
            let using = if self.eat_kw("using").is_some() {
                Some(self.parse_expr())
            } else {
                None
            };
            let body = self.parse_proof_block();
            return Some(Spanned::new(
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                },
                start.merge(self.prev_span()),
            ));
        }

        if self.check_kw("game") && self.is_ident_at(1) {
            if let Some(decl) = self.parse_game_decl(Vec::new(), start) {
                if let TopDecl::Game {
                    name,
                    base,
                    patches,
                    body,
                    ..
                } = decl.node
                {
                    return Some(Spanned::new(
                        ProofItem::Game {
                            name,
                            base,
                            patches,
                            body,
                        },
                        decl.span,
                    ));
                }
            }
            return None;
        }

        if self.check_kw("by") {
            self.advance();
            let mut strategy = self.parse_hop_strategy();
            if self.is_pipe_loss_at(0) {
                self.advance(); // '|'
                self.advance(); // 'loss'
                self.advance(); // ':'
                strategy.loss = Some(Box::new(self.parse_expr()));
            }
            return Some(Spanned::new(
                ProofItem::ByStrategy(strategy),
                start.merge(self.prev_span()),
            ));
        }

        if self.check_kw("check_bound") {
            self.advance();
            let lhs = self.parse_check_bound_expr();
            self.expect(TokenKind::Le, "'<='");
            let rhs = self.parse_check_bound_expr();
            return Some(Spanned::new(
                ProofItem::CheckBound { lhs, rhs },
                start.merge(self.prev_span()),
            ));
        }

        // Could be a hop chain (`A ~> B by ... ~> C by ...`) or a regular Stmt.
        // Parse an expression first if not starting a statement keyword.
        if !self.starts_special_stmt() {
            let expr = self.parse_expr();
            let is_hop = self.check(&TokenKind::HopArrow)
                || (matches!(self.peek().kind, TokenKind::Newline)
                    && matches!(self.peek_at(1).kind, TokenKind::Indent)
                    && matches!(self.peek_at(2).kind, TokenKind::HopArrow));
            if is_hop {
                let mut hops = Vec::new();
                let mut indented = false;
                if matches!(self.peek().kind, TokenKind::Newline) {
                    self.advance();
                    self.advance();
                    indented = true;
                }
                while self.eat(&TokenKind::HopArrow).is_some() {
                    let hop_span = self.prev_span();
                    let prev_by = self.stop_before_by;
                    self.stop_before_by = true;
                    let target = if self.at_line_end()
                        || self.check_kw("by")
                        || self.is_pipe_loss_at(0)
                    {
                        self.error_at(
                            hop_span,
                            "hop arrow `~>` requires a target game expression".to_string(),
                            Some("Write `G0 ~> G1 by <strategy>`.".to_string()),
                        );
                        Spanned::new(Expr::Ident("<error>".to_string()), hop_span)
                    } else {
                        self.parse_expr()
                    };
                    self.stop_before_by = prev_by;
                    let strategy = if self.eat_kw("by").is_some() {
                        self.parse_hop_strategy()
                    } else {
                        self.error_at(
                            hop_span.merge(target.span),
                            "hop arrow `~>` requires a `by <strategy>` justification".to_string(),
                            Some("Write `G0 ~> G1 by <strategy>` (e.g. `by eq`, `by reduction(R)`, `by assumption(DDH)`).".to_string()),
                        );
                        HopStrategy {
                            kind: String::new(),
                            detail: String::new(),
                            args: Vec::new(),
                            loss: None,
                        }
                    };
                    let loss = if self.is_pipe_loss_at(0) {
                        self.advance(); // '|'
                        self.advance(); // 'loss'
                        self.advance(); // ':'
                        Some(self.parse_expr())
                    } else {
                        None
                    };
                    hops.push(HopStep {
                        target,
                        strategy,
                        loss,
                    });
                    if matches!(self.peek().kind, TokenKind::Newline)
                        && matches!(self.peek_at(1).kind, TokenKind::HopArrow)
                    {
                        self.advance();
                    }
                }
                if indented {
                    self.eat(&TokenKind::Newline);
                    self.eat(&TokenKind::Dedent);
                }
                return Some(Spanned::new(
                    ProofItem::HopChain { start: expr, hops },
                    start.merge(self.prev_span()),
                ));
            }
            // Fall through: check assignment/sample/recv/expr stmt.
            let stmt = self.finish_expr_stmt(expr, start);
            let sp = stmt.span;
            return Some(Spanned::new(ProofItem::Stmt(stmt.node), sp));
        }

        let stmt = self.parse_stmt()?;
        let sp = stmt.span;
        Some(Spanned::new(ProofItem::Stmt(stmt.node), sp))
    }

    fn parse_check_bound_expr(&mut self) -> Spanned<Expr> {
        let prev_sp = self.peek().span;
        if self.check_kw("case") && self.is_ident_at(1) {
            let cs = self.advance().span;
            let kind = self.advance();
            let kind_name = match kind.kind.clone() {
                TokenKind::Ident(s) => s,
                _ => unreachable!(),
            };
            if CaseKind::parse(&kind_name).is_none() {
                self.error_at(
                    kind.span,
                    format!(
                        "unknown case kind `{kind_name}` in check_bound (expected `honest`, `corrupt`, `malicious`, or `sim`)"
                    ),
                    Some("Reference a valid case kind in `check_bound`.".to_string()),
                );
            }
            let args = if self.eat(&TokenKind::LParen).is_some() {
                let (_, a) = self.parse_call_args_inner();
                self.expect(TokenKind::RParen, "')'");
                a
            } else {
                Vec::new()
            };
            let end = self.prev_span();
            return Spanned::new(
                Expr::Call {
                    callee: Box::new(Spanned::new(Expr::Ident(format!("case_{kind_name}")), cs.merge(kind.span))),
                    using: Vec::new(),
                    args,
                },
                prev_sp.merge(end),
            );
        }
        // Handle `max(case corrupt(L), case corrupt(S))` inside check_bound.
        if let TokenKind::Ident(name) = self.peek().kind.clone() {
            if matches!(self.peek_at(1).kind, TokenKind::LParen) && (name == "max" || name == "min") {
                let ctok = self.advance();
                self.advance(); // '('
                let mut args = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    let v = self.parse_check_bound_expr();
                    args.push(CallArg { name: None, value: v });
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let end = self
                    .expect(TokenKind::RParen, "')'")
                    .map(|t| t.span)
                    .unwrap_or_else(|| self.prev_span());
                return Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident(name), ctok.span)),
                        using: Vec::new(),
                        args,
                    },
                    ctok.span.merge(end),
                );
            }
        }
        // Parse expression stopping before `<=` so `lhs <= rhs` splits cleanly.
        self.parse_expr_bp(7)
    }

    fn parse_hop_strategy(&mut self) -> HopStrategy {
        let prev_loss = self.stop_before_pipe_loss;
        self.stop_before_pipe_loss = true;

        let kind = self
            .expect_ident("proof strategy")
            .map(|s| s.node)
            .unwrap_or_default();
        let mut detail = String::new();
        let mut args = Vec::new();

        match kind.as_str() {
            "reduce" => {
                let atom = self.parse_expr_no_using();
                let atom_txt = self.slice_tokens_text(atom.span.start, atom.span.end);
                detail = atom_txt;
                args.push(atom);
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            "hybrid" => {
                let var = self
                    .expect_ident("hybrid index variable")
                    .map(|s| s.node)
                    .unwrap_or_default();
                self.expect(TokenKind::In, "'in'");
                let range = self.parse_expr_no_using();
                detail = var;
                args.push(range);
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            "bad_event" => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, call_args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    for a in call_args {
                        args.push(a.value);
                    }
                }
                if self.eat_kw("using").is_some() {
                    let u = self.parse_expr();
                    detail = self.slice_tokens_text(u.span.start, u.span.end);
                    args.push(u);
                }
            }
            "h_coeff" => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let mut parts = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        self.skip_layout();
                        if self.check(&TokenKind::RParen) {
                            break;
                        }
                        let named = if let TokenKind::Ident(n) = self.peek().kind.clone() {
                            if matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::Eq) {
                                self.advance();
                                self.advance();
                                Some(n)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let val = self.parse_expr();
                        let val_txt = self.slice_tokens_text(val.span.start, val.span.end);
                        if let Some(n) = named {
                            parts.push(format!("{n}={val_txt}"));
                        } else {
                            parts.push(val_txt);
                        }
                        args.push(val);
                        self.skip_layout();
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                    detail = parts.join(", ");
                } else if !self.at_line_end() && !self.is_pipe_loss_at(0) && !self.check_kw("using") {
                    let arg = self.parse_expr_no_using();
                    detail = self.slice_tokens_text(arg.span.start, arg.span.end);
                    args.push(arg);
                }
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            _ => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, call_args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    for a in call_args {
                        if let Some(n) = a.name {
                            if !detail.is_empty() {
                                detail.push_str(", ");
                            }
                            detail.push_str(&n);
                        }
                        args.push(a.value);
                    }
                }
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
        }

        self.stop_before_pipe_loss = prev_loss;
        HopStrategy {
            kind,
            detail,
            args,
            loss: None,
        }
    }

    fn parse_expr_no_using(&mut self) -> Spanned<Expr> {
        // Parse expression stopping at contextual `using` or `| loss:`.
        let prev = self.stop_before_by;
        self.stop_before_by = true;
        let e = self.parse_expr();
        self.stop_before_by = prev;
        e
    }
}
