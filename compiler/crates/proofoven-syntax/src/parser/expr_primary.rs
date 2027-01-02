use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_prefix(&mut self) -> Spanned<Expr> {
        let tok = self.peek().clone();
        let expr = match tok.kind {
            TokenKind::Minus => {
                self.advance();
                let inner = self.parse_expr_bp(25);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::Tilde => {
                self.advance();
                let inner = self.parse_expr_bp(25);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::BitNot,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::Not | TokenKind::Bang => {
                self.advance();
                let inner = self.parse_expr_bp(5);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::SampleArrow => {
                self.advance();
                // Parse strictly above BitOr (bp 10) so a trailing comprehension `|` is not swallowed.
                let inner = self.parse_expr_bp(11);
                let span = tok.span.merge(inner.span);
                Spanned::new(Expr::InlineSample(Box::new(inner)), span)
            }
            TokenKind::Pipe => {
                self.advance();
                // Parse strictly above BitOr (bp 10) so the closing '|' is not swallowed.
                let inner = self.parse_expr_bp(11);
                let end = self
                    .expect(TokenKind::Pipe, "'|'")
                    .map(|t| t.span)
                    .unwrap_or(inner.span);
                Spanned::new(Expr::Card(Box::new(inner)), tok.span.merge(end))
            }
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr();
                self.expect(TokenKind::Then, "'then'");
                let then_expr = self.parse_expr();
                self.expect(TokenKind::Else, "'else'");
                let else_expr = self.parse_expr();
                let span = tok.span.merge(else_expr.span);
                Spanned::new(
                    Expr::IfExpr {
                        cond: Box::new(cond),
                        then_expr: Box::new(then_expr),
                        else_expr: Box::new(else_expr),
                    },
                    span,
                )
            }
            TokenKind::Int { raw, radix } => {
                self.advance();
                // Check for explicit bitvector width suffix like `0x1b:8`, `0b10110:5`, or `255:8` (contiguous, no spaces).
                if matches!(self.peek().kind, TokenKind::Colon)
                    && self.peek().span.start == tok.span.end
                    && matches!(self.peek_at(1).kind, TokenKind::Int { radix: 10, .. })
                    && self.peek_at(1).span.start == self.peek().span.end
                {
                    self.advance(); // ':'
                    let wtok = self.advance();
                    let width = match wtok.kind {
                        TokenKind::Int { ref raw, .. } => raw.parse::<usize>().ok(),
                        _ => None,
                    };
                    Spanned::new(
                        Expr::Bits { raw, width },
                        tok.span.merge(wtok.span),
                    )
                } else {
                    Spanned::new(parse_int_expr(&raw, radix), tok.span)
                }
            }
            TokenKind::Float { value, .. } => {
                self.advance();
                Spanned::new(Expr::Float(value), tok.span)
            }
            TokenKind::True => {
                self.advance();
                Spanned::new(Expr::Bool(true), tok.span)
            }
            TokenKind::False => {
                self.advance();
                Spanned::new(Expr::Bool(false), tok.span)
            }
            TokenKind::Str(s) => {
                self.advance();
                Spanned::new(Expr::Str(s), tok.span)
            }
            TokenKind::HexBytes(bs) => {
                self.advance();
                Spanned::new(Expr::HexBytes(bs), tok.span)
            }
            TokenKind::Ident(ref s) if s == "Pr" && matches!(self.peek_at(1).kind, TokenKind::LBracket) => {
                self.advance(); // 'Pr'
                self.advance(); // '['
                let prev_braced = self.in_braced_block;
                self.in_braced_block = false;
                let inner = self.parse_expr();
                self.in_braced_block = prev_braced;
                let end = self
                    .expect(TokenKind::RBracket, "']'")
                    .map(|t| t.span)
                    .unwrap_or(inner.span);
                Spanned::new(Expr::Prob(Box::new(inner)), tok.span.merge(end))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if matches!(self.peek().kind, TokenKind::FatArrow) {
                    self.advance(); // '=>'
                    let body = self.parse_lambda_body();
                    let end = self.prev_span();
                    Spanned::new(
                        Expr::Lambda {
                            params: vec![Param {
                                name,
                                ty: None,
                                default: None,
                                is_secparam: false,
                                is_const: false,
                                attrs: Vec::new(),
                            }],
                            body,
                        },
                        tok.span.merge(end),
                    )
                } else {
                    Spanned::new(Expr::Ident(name), tok.span)
                }
            }
            TokenKind::LParen => {
                if self.is_lambda_paren() {
                    self.parse_lambda_expr()
                } else {
                    self.advance(); // '('
                    let prev_comp = self.stop_before_comp_close.take();
                    let prev_braced = self.in_braced_block;
                    self.in_braced_block = false;
                    let out = if self.check(&TokenKind::RParen) {
                        let end = self.advance().span;
                        Spanned::new(Expr::Tuple(Vec::new()), tok.span.merge(end))
                    } else {
                        let first = self.parse_expr();
                        if self.eat(&TokenKind::Comma).is_some() {
                            let mut elems = vec![first];
                            while !self.check(&TokenKind::RParen)
                                && !self.is_eof()
                                && !self.nesting_limit_hit
                            {
                                elems.push(self.parse_expr());
                                if self.eat(&TokenKind::Comma).is_none() {
                                    break;
                                }
                            }
                            let end = self
                                .expect(TokenKind::RParen, "')'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            Spanned::new(Expr::Tuple(elems), tok.span.merge(end))
                        } else {
                            let end = self
                                .expect(TokenKind::RParen, "')'")
                                .map(|t| t.span)
                                .unwrap_or(first.span);
                            Spanned::new(first.node, tok.span.merge(end))
                        }
                    };
                    self.in_braced_block = prev_braced;
                    self.stop_before_comp_close = prev_comp;
                    out
                }
            }
            TokenKind::LBracket => self.parse_list_or_comp(),
            TokenKind::LBrace => self.parse_brace_expr(),
            TokenKind::Forall | TokenKind::Exists => {
                let kw = if matches!(tok.kind, TokenKind::Forall) {
                    "forall"
                } else {
                    "exists"
                };
                self.advance();
                self.error_code_at(
                    "E_SYN_UNSUPPORTED_QUANTIFIER",
                    tok.span,
                    format!(
                        "quantifier '{kw}' is reserved and not yet supported inside expressions or claim headers"
                    ),
                    Some(
                        "Express universally quantified claims using parameterized lemma/theorem arguments (e.g. `lemma foo(x: T): claim: ...`) or a `property` block."
                            .to_string(),
                    ),
                );
                while !self.is_eof()
                    && !matches!(
                        self.peek().kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RParen
                            | TokenKind::RBracket
                            | TokenKind::RBrace
                    )
                {
                    self.advance();
                }
                Spanned::new(Expr::Ident("<error>".to_string()), tok.span)
            }
            _ => {
                self.advance();
                self.error_at(
                    tok.span,
                    format!("expected expression, found {}", tok.kind.describe()),
                    None,
                );
                Spanned::new(Expr::Ident("<error>".to_string()), tok.span)
            }
        };

        self.parse_postfix_chain(expr)
    }
}

pub(super) fn parse_int_expr(raw: &str, radix: u32) -> Expr {
    let digits = raw
        .strip_prefix("0x")
        .or_else(|| raw.strip_prefix("0X"))
        .or_else(|| raw.strip_prefix("0b"))
        .or_else(|| raw.strip_prefix("0B"))
        .or_else(|| raw.strip_prefix("0o"))
        .or_else(|| raw.strip_prefix("0O"))
        .unwrap_or(raw);
    match i128::from_str_radix(digits, radix) {
        Ok(v) => Expr::Int(v),
        Err(_) => Expr::BigInt(raw.to_string()),
    }
}
