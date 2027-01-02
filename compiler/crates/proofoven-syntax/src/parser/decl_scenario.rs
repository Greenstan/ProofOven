use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_scenario_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'scenario'
        let name = match self.expect(TokenKind::Str(String::new()), "scenario name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        self.expect(TokenKind::For, "'for'");
        let target = self.parse_expr();
        let mut seed = None;
        for inline_attr in self.parse_inline_bracket_attrs() {
            if inline_attr.name == "seed" {
                let parsed_seed = inline_attr.args.first().and_then(|arg| match arg.value.node {
                    Expr::Int(v) if v >= 0 => Some(v as u64),
                    Expr::BigInt(ref s) => {
                        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                            u64::from_str_radix(hex, 16).ok()
                        } else {
                            s.parse::<u64>().ok()
                        }
                    }
                    _ => None,
                });
                if let Some(v) = parsed_seed {
                    seed = Some(v);
                } else {
                    attrs.push(inline_attr);
                }
            } else {
                attrs.push(inline_attr);
            }
        }

        let mut inputs = Vec::new();
        let mut parties = Vec::new();
        let mut attacks = Vec::new();
        let mut steps = Vec::new();
        let mut expects = Vec::new();

        let parse_item = |p: &mut Parser<'_>,
                          inputs: &mut Vec<Spanned<InputBind>>,
                          parties: &mut Vec<String>,
                          attacks: &mut Vec<Spanned<AttackBlock>>,
                          steps: &mut Vec<Spanned<Stmt>>,
                          expects: &mut Vec<Spanned<Expr>>| {
            if p.check_kw("inputs") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.eat(&TokenKind::Newline).is_some() && p.eat(&TokenKind::Indent).is_some() {
                    while !p.check(&TokenKind::Dedent) && !p.is_eof() && !p.nesting_limit_hit {
                        let before = p.pos;
                        if let Some(bind) = p.parse_input_bind() {
                            inputs.push(bind);
                        }
                        p.eat_stmt_end();
                        if p.pos == before && !p.check(&TokenKind::Dedent) && !p.nesting_limit_hit {
                            p.advance();
                        }
                    }
                    p.eat(&TokenKind::Dedent);
                } else {
                    while !p.at_line_end() && !p.nesting_limit_hit {
                        let before = p.pos;
                        if let Some(bind) = p.parse_input_bind() {
                            inputs.push(bind);
                        }
                        if p.eat(&TokenKind::Semicolon).is_none() {
                            break;
                        }
                        if p.pos == before {
                            break;
                        }
                    }
                }
            } else if p.check_kw("parties") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                let line = p.consume_line_text();
                for entry in line.split(',') {
                    let trimmed = entry.trim();
                    if !trimmed.is_empty() {
                        parties.push(trimmed.to_string());
                    }
                }
            } else if p.check_kw("network") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let nspan = p.peek().span;
                p.advance();
                p.advance();
                let _ = p.consume_line_text();
                p.error_at(
                    nspan,
                    "scenario `network:` clauses are not supported".to_string(),
                    Some("Remove the `network:` clause; scenario inputs and message steps are evaluated directly.".to_string()),
                );
            } else if p.check_kw("attack") && p.is_ident_at(1) {
                let astart = p.advance().span;
                if let Some(aname) = p.expect_ident("attack name") {
                    let (handlers, abody) = p.parse_attack_block_structured(&aname.node);
                    attacks.push(Spanned::new(
                        AttackBlock {
                            name: aname.node,
                            body: abody,
                            handlers,
                        },
                        astart.merge(p.prev_span()),
                    ));
                }
            } else if p.check_kw("expect") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.eat(&TokenKind::Newline).is_some() && p.eat(&TokenKind::Indent).is_some() {
                    while !p.check(&TokenKind::Dedent) && !p.is_eof() && !p.nesting_limit_hit {
                        let before = p.pos;
                        expects.push(p.parse_expr());
                        p.eat(&TokenKind::Comma);
                        p.eat_stmt_end();
                        if p.pos == before && !p.check(&TokenKind::Dedent) && !p.nesting_limit_hit {
                            p.advance();
                        }
                    }
                    p.eat(&TokenKind::Dedent);
                } else {
                    while !p.at_line_end() && !p.nesting_limit_hit {
                        let before = p.pos;
                        expects.push(p.parse_expr());
                        if p.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                        if p.pos == before {
                            break;
                        }
                    }
                }
            } else if let Some(stmt) = p.parse_stmt() {
                steps.push(stmt);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                parse_item(
                    self,
                    &mut inputs,
                    &mut parties,
                    &mut attacks,
                    &mut steps,
                    &mut expects,
                );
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
                    parse_item(
                        self,
                        &mut inputs,
                        &mut parties,
                        &mut attacks,
                        &mut steps,
                        &mut expects,
                    );
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }

        Some(Spanned::new(
            TopDecl::Scenario {
                attrs,
                name,
                target,
                seed,
                inputs,
                parties,
                attacks,
                steps,
                expects,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_input_bind(&mut self) -> Option<Spanned<InputBind>> {
        let start = self.peek().span;
        let target = self.parse_dot_path();
        if target.is_empty() {
            return None;
        }

        // Special form: `L.coins("zkp_nonce", round = 2) = 0x0000_0001`
        if target.last().map(|s| s.as_str()) == Some("coins") && self.eat(&TokenKind::LParen).is_some() {
            let label = match self.expect(TokenKind::Str(String::new()), "coin tape label") {
                Some(Token {
                    kind: TokenKind::Str(s),
                    ..
                }) => s,
                _ => String::new(),
            };
            let mut round: Option<Spanned<Expr>> = None;
            while self.eat(&TokenKind::Comma).is_some() {
                if self.check(&TokenKind::RParen) {
                    break;
                }
                let arg = self.parse_single_call_arg();
                match (&arg.name, arg.value) {
                    (Some(k), v) if k == "round" => round = Some(v),
                    (Some(k), _) => {
                        self.error_at(
                            start.merge(self.prev_span()),
                            format!("unknown coin tape argument `{k}` (expected `round = <int>`)"),
                            Some("Use `Party.coins(\"label\", round = r) = value`.".to_string()),
                        );
                    }
                    (None, _) => {}
                }
            }
            self.expect(TokenKind::RParen, "')'");
            self.expect(TokenKind::Eq, "'='");
            let value = self.parse_expr();
            return Some(Spanned::new(
                InputBind {
                    target,
                    index: None,
                    kind: InputBindKind::Coins { label, round, value },
                },
                start.merge(self.prev_span()),
            ));
        }

        let index = if self.eat(&TokenKind::LBracket).is_some() {
            let idx = self.parse_expr();
            self.expect(TokenKind::RBracket, "']'");
            Some(idx)
        } else {
            None
        };

        let kind = if self.eat(&TokenKind::Eq).is_some() {
            InputBindKind::Exact(self.parse_expr())
        } else if self.eat(&TokenKind::SampleArrow).is_some() {
            let dist = self.parse_expr();
            let constraint = if self.eat_kw("where").is_some() {
                Some(self.parse_expr())
            } else if matches!(self.peek().kind, TokenKind::Newline)
                && matches!(self.peek_at(1).kind, TokenKind::Indent)
                && self.check_kw_at(2, "where")
            {
                self.advance(); // Newline
                self.advance(); // Indent
                self.advance(); // 'where'
                let c = self.parse_expr();
                self.eat(&TokenKind::Newline);
                self.eat(&TokenKind::Dedent);
                Some(c)
            } else {
                None
            };
            InputBindKind::Random { dist, constraint }
        } else if self.eat(&TokenKind::LeftArrow).is_some() {
            InputBindKind::Generator(self.parse_expr())
        } else {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!("expected '=', '<-$', or '<-' in input binding, found {}", tok.kind.describe()),
                None,
            );
            return None;
        };

        Some(Spanned::new(
            InputBind {
                target,
                index,
                kind,
            },
            start.merge(self.prev_span()),
        ))
    }
}
