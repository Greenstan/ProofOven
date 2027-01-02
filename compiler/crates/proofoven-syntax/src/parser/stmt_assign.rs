use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;
use super::pattern::expr_to_pattern;

impl<'a> Parser<'a> {
    pub(super) fn finish_expr_stmt(&mut self, lhs: Spanned<Expr>, start: Span) -> Spanned<Stmt> {
        if self.eat(&TokenKind::Eq).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid assignment target".to_string(),
                    Some(
                        "assignment target must be an identifier, tuple, index, or field"
                            .to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let value = self.parse_expr();
            Spanned::new(
                Stmt::Assign {
                    pattern,
                    ty: None,
                    value,
                },
                start.merge(self.prev_span()),
            )
        } else if let Some(op) = compound_assign_op(&self.peek().kind) {
            self.advance();
            let rhs = self.parse_expr();
            let full_span = start.merge(self.prev_span());
            if !is_valid_place_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid target for compound assignment".to_string(),
                    Some(
                        "compound assignment target must be an identifier, index, or field"
                            .to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs.clone());
            let val_span = lhs.span.merge(rhs.span);
            let value = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                val_span,
            );
            Spanned::new(
                Stmt::Assign {
                    pattern,
                    ty: None,
                    value,
                },
                full_span,
            )
        } else if self.eat(&TokenKind::SampleArrow).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid sampling target".to_string(),
                    Some(
                        "sampling target must be an identifier, tuple, index, or field".to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let dist = self.parse_expr();
            Spanned::new(
                Stmt::Sample {
                    pattern,
                    ty: None,
                    dist,
                },
                start.merge(self.prev_span()),
            )
        } else if self.eat(&TokenKind::LeftArrow).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid binding target".to_string(),
                    Some(
                        "binding target must be an identifier, tuple, index, or field".to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let from_recv = self.eat(&TokenKind::Recv).is_some();
            let source = self
                .reject_unsupported_quantum_binding()
                .unwrap_or_else(|| self.parse_expr());
            Spanned::new(
                Stmt::Recv {
                    pattern,
                    ty: None,
                    source,
                    from_recv,
                },
                start.merge(self.prev_span()),
            )
        } else if self.check(&TokenKind::Colon) && self.looks_like_typed_assign() {
            self.advance(); // ':'
            let ty = self.parse_type();
            if self.eat(&TokenKind::Eq).is_some() {
                if !is_valid_assign_target(&lhs.node) {
                    self.error_code_at(
                        "E_SYN_INVALID_ASSIGN_TARGET",
                        lhs.span,
                        "invalid assignment target".to_string(),
                        Some(
                            "assignment target must be an identifier, tuple, index, or field"
                                .to_string(),
                        ),
                    );
                }
                let pattern = expr_to_pattern(lhs);
                let value = self.parse_expr();
                Spanned::new(
                    Stmt::Assign {
                        pattern,
                        ty: Some(ty),
                        value,
                    },
                    start.merge(self.prev_span()),
                )
            } else if self.eat(&TokenKind::SampleArrow).is_some() {
                if !is_valid_assign_target(&lhs.node) {
                    self.error_code_at(
                        "E_SYN_INVALID_ASSIGN_TARGET",
                        lhs.span,
                        "invalid sampling target".to_string(),
                        Some(
                            "sampling target must be an identifier, tuple, index, or field"
                                .to_string(),
                        ),
                    );
                }
                let pattern = expr_to_pattern(lhs);
                let dist = self.parse_expr();
                Spanned::new(
                    Stmt::Sample {
                        pattern,
                        ty: Some(ty),
                        dist,
                    },
                    start.merge(self.prev_span()),
                )
            } else if self.eat(&TokenKind::LeftArrow).is_some() {
                if !is_valid_assign_target(&lhs.node) {
                    self.error_code_at(
                        "E_SYN_INVALID_ASSIGN_TARGET",
                        lhs.span,
                        "invalid binding target".to_string(),
                        Some(
                            "binding target must be an identifier, tuple, index, or field"
                                .to_string(),
                        ),
                    );
                }
                let pattern = expr_to_pattern(lhs);
                let from_recv = self.eat(&TokenKind::Recv).is_some();
                let source = self
                    .reject_unsupported_quantum_binding()
                    .unwrap_or_else(|| self.parse_expr());
                Spanned::new(
                    Stmt::Recv {
                        pattern,
                        ty: Some(ty),
                        source,
                        from_recv,
                    },
                    start.merge(self.prev_span()),
                )
            } else {
                self.error_at(
                    self.peek().span,
                    "expected '=', '<-$', or '<-' after type annotation".to_string(),
                    None,
                );
                Spanned::new(Stmt::Expr(lhs), start.merge(self.prev_span()))
            }
        } else {
            let sp = lhs.span;
            Spanned::new(Stmt::Expr(lhs), sp)
        }
    }

    fn looks_like_typed_assign(&self) -> bool {
        // Scan ahead past type tokens to see if an `=` appears before newline/semicolon.
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RParen | TokenKind::RBracket => depth = depth.saturating_sub(1),
                TokenKind::Eq | TokenKind::SampleArrow | TokenKind::LeftArrow if depth == 0 => {
                    return true;
                }
                TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::Eof
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn parse_let_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'let'
        self.eat_kw("mut");
        let pattern = self.parse_pattern();
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        if self.eat(&TokenKind::SampleArrow).is_some() {
            let dist = self.parse_expr();
            return Spanned::new(
                Stmt::Sample { pattern, ty, dist },
                start.merge(self.prev_span()),
            );
        }
        if self.eat(&TokenKind::LeftArrow).is_some() {
            let from_recv = self.eat(&TokenKind::Recv).is_some();
            let source = self
                .reject_unsupported_quantum_binding()
                .unwrap_or_else(|| self.parse_expr());
            return Spanned::new(
                Stmt::Recv {
                    pattern,
                    ty,
                    source,
                    from_recv,
                },
                start.merge(self.prev_span()),
            );
        }
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Spanned::new(
            Stmt::Assign { pattern, ty, value },
            start.merge(self.prev_span()),
        )
    }
}

fn compound_assign_op(kind: &TokenKind) -> Option<BinOp> {
    match kind {
        TokenKind::PlusEq => Some(BinOp::Add),
        TokenKind::MinusEq => Some(BinOp::Sub),
        TokenKind::StarEq => Some(BinOp::Mul),
        TokenKind::SlashEq => Some(BinOp::Div),
        TokenKind::PercentEq => Some(BinOp::Mod),
        TokenKind::XorEq => Some(BinOp::Xor),
        TokenKind::AmpEq => Some(BinOp::BitAnd),
        TokenKind::PipeEq => Some(BinOp::BitOr),
        TokenKind::ShlEq => Some(BinOp::Shl),
        TokenKind::ShrEq => Some(BinOp::Shr),
        _ => None,
    }
}

fn is_valid_place_target(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Index { base, .. } | Expr::Field { base, .. } => is_valid_place_target(&base.node),
        _ => false,
    }
}

fn is_valid_assign_target(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Tuple(elems) => {
            !elems.is_empty() && elems.iter().all(|e| is_valid_assign_target(&e.node))
        }
        Expr::Index { base, .. } | Expr::Field { base, .. } => is_valid_place_target(&base.node),
        _ => false,
    }
}
