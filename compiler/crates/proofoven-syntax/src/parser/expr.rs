use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------
    // Expressions (Pratt parser matching grammar-and-proof-dsl.md §2.3)
    // ------------------------------------------------------------------

    pub(super) fn parse_expr(&mut self) -> Spanned<Expr> {
        self.parse_expr_bp(0)
    }

    pub(super) fn parse_expr_bp(&mut self, min_bp: u8) -> Spanned<Expr> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "expression") {
            return Spanned::new(Expr::Ident("<error>".to_string()), span);
        }
        let res = self.parse_expr_bp_inner(min_bp);
        self.leave_nesting();
        res
    }

    fn parse_expr_bp_inner(&mut self, min_bp: u8) -> Spanned<Expr> {
        let mut lhs = self.parse_prefix();

        loop {
            if self.nesting_limit_hit {
                break;
            }
            // Avoid merging separate statements across lines inside `{ ... }` braced blocks
            // when the next token begins a new line after the end of `lhs`.
            if self.in_braced_block && self.peek().span.line > self.prev_span().line {
                break;
            }

            if self.stop_before_pipe_loss && self.is_pipe_loss_at(0) {
                break;
            }
            if self.stop_before_by
                && (self.check_kw("by") || self.check_kw("using"))
            {
                break;
            }
            if let Some(ref close_kind) = self.stop_before_comp_close {
                if matches!(self.peek().kind, TokenKind::Pipe)
                    && self.is_comprehension_bar(close_kind)
                {
                    break;
                }
            }

            // Pipe operator `|>` (left-associative, bp (8, 9), strictly above comparisons and below BitOr).
            if matches!(self.peek().kind, TokenKind::PipeGt) {
                if 8 < min_bp {
                    break;
                }
                self.advance();
                lhs = self.parse_pipe_rhs(lhs);
                continue;
            }

            // Range operators `..` and `..=` (prec 7, non-assoc).
            if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                if 7 < min_bp {
                    break;
                }
                let op_tok = self.advance();
                let inclusive = matches!(op_tok.kind, TokenKind::DotDotEq);
                let rhs = self.parse_expr_bp(8);
                let span = lhs.span.merge(rhs.span);
                lhs = Spanned::new(
                    Expr::Range {
                        start: Box::new(lhs),
                        end: Box::new(rhs),
                        inclusive,
                    },
                    span,
                );
                continue;
            }

            // Contextual `realizes` infix operator (for `claim: Proto realizes Func`).
            if self.check_kw("realizes")
                && !matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
            {
                if 1 < min_bp {
                    break;
                }
                self.advance();
                let rhs = self.parse_expr_bp(2);
                let span = lhs.span.merge(rhs.span);
                lhs = Spanned::new(
                    Expr::Realizes {
                        proto: Box::new(lhs),
                        func: Box::new(rhs),
                    },
                    span,
                );
                continue;
            }

            // Contextual `indiff` infix operator (for `claim: Construction indiff IdealPrimitive using Sim`).
            if self.check_kw("indiff")
                && !matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
            {
                if 1 < min_bp {
                    break;
                }
                self.advance();
                let prev_by = self.stop_before_by;
                self.stop_before_by = true;
                let ideal = self.parse_expr_bp(2);
                self.stop_before_by = prev_by;
                let simulator = if self.eat_kw("using").is_some() {
                    Some(Box::new(self.parse_expr_bp(2)))
                } else {
                    None
                };
                let end_span = simulator.as_ref().map(|s| s.span).unwrap_or(ideal.span);
                let span = lhs.span.merge(end_span);
                lhs = Spanned::new(
                    Expr::Indiff {
                        construction: Box::new(lhs),
                        ideal: Box::new(ideal),
                        simulator,
                    },
                    span,
                );
                continue;
            }

            let Some((op, l_bp, r_bp)) = self.infix_op() else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.advance();
            let rhs = self.parse_expr_bp(r_bp);
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }

        lhs
    }

    /// Returns `(BinOp, l_bp, r_bp)` scaled by 2 relative to the spec table.
    fn infix_op(&self) -> Option<(BinOp, u8, u8)> {
        match &self.peek().kind {
            TokenKind::Iff => Some((BinOp::Iff, 1, 1)),
            TokenKind::Implies => Some((BinOp::Implies, 1, 1)),
            TokenKind::Or => Some((BinOp::Or, 2, 3)),
            TokenKind::And | TokenKind::AmpAmp => Some((BinOp::And, 4, 5)),
            TokenKind::EqEq => Some((BinOp::Eq, 6, 7)),
            TokenKind::NotEq => Some((BinOp::Ne, 6, 7)),
            TokenKind::Lt => Some((BinOp::Lt, 6, 7)),
            TokenKind::Le => Some((BinOp::Le, 6, 7)),
            TokenKind::Gt => Some((BinOp::Gt, 6, 7)),
            TokenKind::Ge => Some((BinOp::Ge, 6, 7)),
            TokenKind::In => Some((BinOp::In, 6, 7)),
            TokenKind::Indist => Some((BinOp::Indist, 6, 7)),
            TokenKind::IndistComp => Some((BinOp::IndistComp, 6, 7)),
            TokenKind::IndistStat => Some((BinOp::IndistStat, 6, 7)),
            TokenKind::IndistPerf => Some((BinOp::IndistPerf, 6, 7)),
            TokenKind::Pipe => Some((BinOp::BitOr, 10, 11)),
            TokenKind::Xor => Some((BinOp::Xor, 12, 13)),
            TokenKind::Amp => Some((BinOp::BitAnd, 14, 15)),
            TokenKind::PipePipe => Some((BinOp::Concat, 16, 17)),
            TokenKind::RotL => Some((BinOp::RotL, 18, 19)),
            TokenKind::RotR => Some((BinOp::RotR, 18, 19)),
            TokenKind::Shl => Some((BinOp::Shl, 18, 19)),
            TokenKind::Shr => Some((BinOp::Shr, 18, 19)),
            TokenKind::Plus => Some((BinOp::Add, 20, 21)),
            TokenKind::Minus => Some((BinOp::Sub, 20, 21)),
            TokenKind::Star => Some((BinOp::Mul, 22, 23)),
            TokenKind::Slash => Some((BinOp::Div, 22, 23)),
            TokenKind::Percent => Some((BinOp::Mod, 22, 23)),
            TokenKind::SeqComp => Some((BinOp::After, 24, 25)),
            TokenKind::Caret => Some((BinOp::Pow, 26, 26)), // right-associative!
            TokenKind::Ident(s) => {
                // Contextual binary operators: never consume when starting an assignment `op =`.
                if matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon) {
                    return None;
                }
                match s.as_str() {
                    "inter" => Some((BinOp::Inter, 17, 18)),
                    "union" => Some((BinOp::Union, 16, 17)),
                    "clmul" => Some((BinOp::ClMul, 22, 23)),
                    "tensor" => Some((BinOp::Tensor, 24, 25)),
                    "after" => Some((BinOp::After, 24, 25)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn parse_pipe_rhs(&mut self, lhs: Spanned<Expr>) -> Spanned<Expr> {
        let binop = match &self.peek().kind {
            TokenKind::Xor if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::Xor),
            TokenKind::And if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::And),
            TokenKind::Or if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::Or),
            _ => None,
        };
        if let Some(op) = binop {
            self.advance(); // 'xor' / 'and' / 'or'
            self.advance(); // '('
            let prev_comp = self.stop_before_comp_close.take();
            let prev_braced = self.in_braced_block;
            self.in_braced_block = false;
            let arg = self.parse_expr();
            self.in_braced_block = prev_braced;
            self.stop_before_comp_close = prev_comp;
            let end = self
                .expect(TokenKind::RParen, "')'")
                .map(|t| t.span)
                .unwrap_or(arg.span);
            // Respect operator precedence after `|> xor(k)` / `|> and(y)` / `|> or(y)`
            // so e.g. `x |> xor(k) * m` parses as `x xor (k * m)` (AUD-SYN-72).
            let cont_bp = match op {
                BinOp::Xor => 13,
                BinOp::And | BinOp::Or => 9,
                _ => 9,
            };
            let mut rhs = arg;
            while !self.nesting_limit_hit {
                if self.in_braced_block && self.peek().span.line > self.prev_span().line {
                    break;
                }
                let Some((next_op, l_bp, r_bp)) = self.infix_op() else {
                    break;
                };
                if l_bp < cont_bp {
                    break;
                }
                self.advance();
                let tail = self.parse_expr_bp(r_bp);
                let sp = rhs.span.merge(tail.span);
                rhs = Spanned::new(
                    Expr::Binary {
                        op: next_op,
                        lhs: Box::new(rhs),
                        rhs: Box::new(tail),
                    },
                    sp,
                );
            }
            let span = lhs.span.merge(end.merge(rhs.span));
            return Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }

        // Parse only a single prefix+postfix callee expression so `3 |> dbl + 1`
        // and `3 |> dbl(2) + 1` parse as `(3 |> dbl) + 1` / `(3 |> dbl(2)) + 1` (R5-SYN-05).
        let rhs = self.parse_prefix();
        let span = lhs.span.merge(rhs.span);
        match rhs.node {
            Expr::Call {
                callee,
                using,
                mut args,
            } => {
                args.insert(
                    0,
                    CallArg {
                        name: None,
                        value: lhs,
                    },
                );
                Spanned::new(Expr::Call { callee, using, args }, span)
            }
            _ => Spanned::new(
                Expr::Call {
                    callee: Box::new(rhs),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: lhs,
                    }],
                },
                span,
            ),
        }
    }
}
