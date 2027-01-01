use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_postfix_chain(&mut self, mut expr: Spanned<Expr>) -> Spanned<Expr> {
        // Postfix chain: calls, indexing, slicing, field access.
        loop {
            if self.nesting_limit_hit {
                break;
            }
            if self.in_braced_block && self.peek().span.line > expr.span.line {
                break;
            }
            match self.peek().kind {
                TokenKind::LParen => {
                    // Leave `(@ expected_iters(...))` for `while` headers instead of parsing as a call.
                    if matches!(self.peek_at(1).kind, TokenKind::At) {
                        break;
                    }
                    self.advance();
                    let (using, args) = self.parse_call_args_inner();
                    let mut end = self
                        .expect(TokenKind::RParen, "')'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());

                    // Support `PSI_CA(using H = SHA256)(S.InitSet = ..., ...)` as a single Call node.
                    let mut final_args = if !using.is_empty()
                        && args.is_empty()
                        && matches!(self.peek().kind, TokenKind::LParen)
                    {
                        self.advance();
                        let (_, more_args) = self.parse_call_args_inner();
                        end = self
                            .expect(TokenKind::RParen, "')'")
                            .map(|t| t.span)
                            .unwrap_or_else(|| self.prev_span());
                        more_args
                    } else {
                        args
                    };

                    // Fold GF(2)[X] polynomial literal in second argument of `GF(2^n, poly)` into its bitmask.
                    if matches!(&expr.node, Expr::Ident(name) if name == "GF")
                        && final_args.len() == 2
                        && final_args[1].name.is_none()
                    {
                        if let Some(mask) = fold_gf2_poly(&final_args[1].value.node) {
                            final_args[1].value.node = Expr::Int(mask as i128);
                        }
                    }

                    let span = expr.span.merge(end);
                    expr = Spanned::new(
                        Expr::Call {
                            callee: Box::new(expr),
                            using,
                            args: final_args,
                        },
                        span,
                    );
                }
                TokenKind::LBracket => {
                    // Leave inline attribute brackets like `[seed = 0xC0FFEE]` for enclosing decls.
                    if self.looks_like_named_attr_bracket() {
                        break;
                    }
                    self.advance();
                    let prev_comp = self.stop_before_comp_close.take();
                    if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                        self.advance();
                        let end_idx = if self.check(&TokenKind::RBracket) {
                            None
                        } else {
                            Some(Box::new(self.parse_expr_bp(8)))
                        };
                        let close = self
                            .expect(TokenKind::RBracket, "']'")
                            .map(|t| t.span)
                            .unwrap_or_else(|| self.prev_span());
                        let span = expr.span.merge(close);
                        expr = Spanned::new(
                            Expr::Slice {
                                base: Box::new(expr),
                                start: None,
                                end: end_idx,
                            },
                            span,
                        );
                    } else {
                        let first = self.parse_expr_bp(8);
                        if matches!(self.peek().kind, TokenKind::Colon) {
                            // EVL-10: explicit bit-range syntax `a[i : w]` (start bit i, width w bits).
                            self.advance();
                            let width = self.parse_expr_bp(8);
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            let name_span = Span::new(span.start, span.start + 11, span.line, span.col);
                            expr = Spanned::new(
                                Expr::Call {
                                    callee: Box::new(Spanned::new(
                                        Expr::Ident("__bit_slice".to_string()),
                                        name_span,
                                    )),
                                    using: Vec::new(),
                                    args: vec![
                                        CallArg {
                                            name: None,
                                            value: expr,
                                        },
                                        CallArg {
                                            name: None,
                                            value: first,
                                        },
                                        CallArg {
                                            name: None,
                                            value: width,
                                        },
                                    ],
                                },
                                span,
                            );
                        } else if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                            self.advance();
                            let end_idx = if self.check(&TokenKind::RBracket) {
                                None
                            } else {
                                Some(Box::new(self.parse_expr_bp(8)))
                            };
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            expr = Spanned::new(
                                Expr::Slice {
                                    base: Box::new(expr),
                                    start: Some(Box::new(first)),
                                    end: end_idx,
                                },
                                span,
                            );
                        } else if let Expr::Bits { raw, width: Some(w) } = &first.node {
                            // EVL-10: no-space `a[0:8]` was lexed/parsed as a width-8
                            // bit literal starting at 0; interpret it as the explicit
                            // bit-range `a[0 : 8]` (start bit 0, width 8).
                            let start = Spanned::new(
                                Expr::Bits {
                                    raw: raw.clone(),
                                    width: None,
                                },
                                first.span,
                            );
                            let width_expr = Spanned::new(Expr::Int(*w as i128), first.span);
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            let name_span = Span::new(span.start, span.start + 11, span.line, span.col);
                            expr = Spanned::new(
                                Expr::Call {
                                    callee: Box::new(Spanned::new(
                                        Expr::Ident("__bit_slice".to_string()),
                                        name_span,
                                    )),
                                    using: Vec::new(),
                                    args: vec![
                                        CallArg { name: None, value: expr },
                                        CallArg { name: None, value: start },
                                        CallArg { name: None, value: width_expr },
                                    ],
                                },
                                span,
                            );
                        } else {
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            expr = Spanned::new(
                                Expr::Index {
                                    base: Box::new(expr),
                                    index: Box::new(first),
                                },
                                span,
                            );
                        }
                    }
                    self.stop_before_comp_close = prev_comp;
                }
                TokenKind::Dot => {
                    self.advance();
                    if let Some(field) = self.eat_field_name() {
                        let span = expr.span.merge(field.span);
                        expr = Spanned::new(
                            Expr::Field {
                                base: Box::new(expr),
                                field: field.node,
                            },
                            span,
                        );
                    } else {
                        let tok = self.peek().clone();
                        self.error_at(
                            tok.span,
                            format!("expected field name after '.', found {}", tok.kind.describe()),
                            None,
                        );
                        break;
                    }
                }
                TokenKind::LBrace
                    if matches!(&expr.node, Expr::Ident(n) if n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                        && matches!(self.peek_at(1).kind, TokenKind::Ident(_))
                        && matches!(self.peek_at(2).kind, TokenKind::Colon) =>
                {
                    self.advance(); // '{'
                    let mut args = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                        if let Some(field) = self.eat_field_name() {
                            self.expect(TokenKind::Colon, "':'");
                            let value = self.parse_expr();
                            args.push(CallArg {
                                name: Some(field.node),
                                value,
                            });
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let close = self
                        .expect(TokenKind::RBrace, "'}'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());
                    let span = expr.span.merge(close);
                    expr = Spanned::new(
                        Expr::Call {
                            callee: Box::new(expr),
                            using: Vec::new(),
                            args,
                        },
                        span,
                    );
                }
                TokenKind::Caret if self.is_postfix_inv() => {
                    self.advance(); // '^'
                    self.advance(); // '-'
                    let one_tok = self.advance(); // '1'
                    let span = expr.span.merge(one_tok.span);
                    expr = Spanned::new(
                        Expr::Unary {
                            op: UnaryOp::Inv,
                            expr: Box::new(expr),
                        },
                        span,
                    );
                }
                _ => break,
            }
        }

        expr
    }

    /// Recognizes the exact 3-token postfix inverse sequence `^ - 1` (decimal `1`, not a
    /// `:width` bit literal) at postfix precedence (Spec 13 D7 / Spec 14 SYN-23).
    fn is_postfix_inv(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Caret)
            || !matches!(self.peek_at(1).kind, TokenKind::Minus)
        {
            return false;
        }
        let one_tok = self.peek_at(2);
        if !matches!(&one_tok.kind, TokenKind::Int { raw, radix: 10 } if raw == "1") {
            return false;
        }
        let is_bit_width = matches!(self.peek_at(3).kind, TokenKind::Colon)
            && self.peek_at(3).span.start == one_tok.span.end
            && matches!(self.peek_at(4).kind, TokenKind::Int { radix: 10, .. })
            && self.peek_at(4).span.start == self.peek_at(3).span.end;
        !is_bit_width
    }

    pub(super) fn parse_call_args_inner(&mut self) -> (Vec<(String, Spanned<Expr>)>, Vec<CallArg>) {
        let prev_comp = self.stop_before_comp_close.take();
        let mut using = Vec::new();
        let mut args = Vec::new();

        if self.check_kw("using") && self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq) {
            self.advance(); // 'using'
            let mut seen_using: Vec<String> = Vec::new();
            loop {
                if let Some(id) = self.expect_ident("override name") {
                    if seen_using.iter().any(|n| n == &id.node) {
                        self.error_at(
                            id.span,
                            format!("duplicate `using` override `{}`", id.node),
                            Some("Specify each `using` override at most once.".to_string()),
                        );
                    } else {
                        seen_using.push(id.node.clone());
                    }
                    self.expect(TokenKind::Eq, "'='");
                    let val = self.parse_expr();
                    using.push((id.node, val));
                } else {
                    break;
                }
                if self.eat(&TokenKind::Comma).is_some() {
                    if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::Eq) {
                        continue;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if !self.check(&TokenKind::RParen) {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    "`using` overrides cannot be combined with arguments in the same call parentheses"
                        .to_string(),
                    Some(
                        "Put `using` in its own call group, e.g. `f(using H = SHA256)(x = 1)`."
                            .to_string(),
                    ),
                );
            }
        }

        let mut seen_named: Vec<String> = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() {
            let arg_start = self.peek().span;
            let arg = self.parse_single_call_arg();
            if let Some(ref name) = arg.name {
                if seen_named.iter().any(|n| n == name) {
                    self.error_at(
                        arg_start,
                        format!("duplicate named argument `{name}` in call"),
                        Some("Provide each named argument at most once.".to_string()),
                    );
                } else {
                    seen_named.push(name.clone());
                }
            }
            args.push(arg);
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.stop_before_comp_close = prev_comp;
        (using, args)
    }

    pub(super) fn parse_single_call_arg(&mut self) -> CallArg {
        if self.check_kw("using") {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                "`using` overrides must appear at the start of a call argument list".to_string(),
                Some("Write `f(using H = SHA256)` or `f(using H = SHA256)(args...)`.".to_string()),
            );
            self.advance();
        }
        // Support dotted named call args like `S.InitSet = {1, 2}` and normal `key = val`.
        if let Some((name, consumed)) = self.looks_like_named_call_arg() {
            for _ in 0..consumed {
                self.advance();
            }
            self.advance(); // '='
            let value = self.parse_expr();
            return CallArg {
                name: Some(name),
                value,
            };
        }
        CallArg {
            name: None,
            value: self.parse_expr(),
        }
    }

    fn looks_like_named_call_arg(&self) -> Option<(String, usize)> {
        let mut i = 0usize;
        let mut parts = Vec::new();
        loop {
            match &self.peek_at(i).kind {
                TokenKind::Ident(s) => {
                    parts.push(s.clone());
                    i += 1;
                }
                _ => return None,
            }
            if matches!(self.peek_at(i).kind, TokenKind::Dot) {
                i += 1;
                continue;
            }
            if matches!(self.peek_at(i).kind, TokenKind::Eq) {
                return Some((parts.join("."), i));
            }
            return None;
        }
    }
}

/// Fold a pure GF(2)[X] polynomial expression (built from `X`/`x`, `0`/`1`, `+`/`xor`, and `^`
/// with integer exponent `0..=63`) into its bitmask (e.g. `X^8 + X^4 + X^3 + X + 1` -> `0x11b`).
/// Plain integer literals and bare variables are left untouched.
fn fold_gf2_poly(expr: &Expr) -> Option<u64> {
    if !matches!(
        expr,
        Expr::Binary {
            op: BinOp::Add | BinOp::Xor | BinOp::Pow,
            ..
        }
    ) {
        return None;
    }
    let (mask, has_var) = eval_gf2_poly(expr)?;
    if has_var {
        Some(mask)
    } else {
        None
    }
}

fn eval_gf2_poly(expr: &Expr) -> Option<(u64, bool)> {
    match expr {
        Expr::Ident(s) if s == "X" || s == "x" => Some((0b10u64, true)),
        Expr::Int(0) => Some((0u64, false)),
        Expr::Int(1) => Some((1u64, false)),
        Expr::Binary {
            op: BinOp::Add | BinOp::Xor,
            lhs,
            rhs,
        } => {
            let (lm, lv) = eval_gf2_poly(&lhs.node)?;
            let (rm, rv) = eval_gf2_poly(&rhs.node)?;
            Some((lm ^ rm, lv || rv))
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            if matches!(&lhs.node, Expr::Ident(s) if s == "X" || s == "x") {
                if let Expr::Int(exp) = rhs.node {
                    if (0..=63).contains(&exp) {
                        return Some((1u64 << (exp as u32), true));
                    }
                }
            }
            None
        }
        _ => None,
    }
}
