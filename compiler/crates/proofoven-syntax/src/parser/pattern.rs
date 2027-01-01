use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------
    // Patterns
    // ------------------------------------------------------------------

    pub(super) fn parse_pattern(&mut self) -> Pattern {
        let span = self.peek().span;
        if !self.enter_nesting(span, "pattern") {
            return Pattern::Wildcard;
        }
        let res = self.parse_pattern_inner();
        self.leave_nesting();
        res
    }

    fn parse_pattern_args(&mut self) -> Vec<Pattern> {
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
            args.push(self.parse_pattern());
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen, "')'");
        args
    }

    fn parse_pattern_inner(&mut self) -> Pattern {
        match self.peek().kind.clone() {
            TokenKind::LParen => {
                self.advance();
                let mut pats = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
                    pats.push(self.parse_pattern());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
                if pats.len() == 1 {
                    pats.into_iter().next().unwrap()
                } else {
                    Pattern::Tuple(pats)
                }
            }
            TokenKind::Ident(name) => {
                let _ = self.advance().span;
                if name == "_" {
                    Pattern::Wildcard
                } else if self.check(&TokenKind::Dot) {
                    let mut parts = vec![name];
                    while self.eat(&TokenKind::Dot).is_some() {
                        if let Some(seg) = self.eat_field_name() {
                            parts.push(seg.node);
                        } else {
                            let tok = self.peek().clone();
                            self.error_at(
                                tok.span,
                                format!(
                                    "expected field or variant name after '.', found {}",
                                    tok.kind.describe()
                                ),
                                None,
                            );
                            break;
                        }
                    }
                    if self.eat(&TokenKind::LParen).is_some() {
                        let args = self.parse_pattern_args();
                        Pattern::Constructor {
                            name: parts.join("."),
                            args,
                        }
                    } else {
                        let field = parts.pop().unwrap_or_default();
                        let base = parts.join(".");
                        Pattern::Field { base, field }
                    }
                } else if self.eat(&TokenKind::LParen).is_some() {
                    let args = self.parse_pattern_args();
                    Pattern::Constructor { name, args }
                } else if self.eat(&TokenKind::LBracket).is_some() {
                    let index = self.parse_expr();
                    self.expect(TokenKind::RBracket, "']'");
                    Pattern::Index {
                        base: name,
                        index: Box::new(index),
                    }
                } else {
                    Pattern::Ident(name)
                }
            }
            TokenKind::Int { .. }
            | TokenKind::Float { .. }
            | TokenKind::Str(_)
            | TokenKind::HexBytes(_)
            | TokenKind::True
            | TokenKind::False
            | TokenKind::Minus => {
                let lit = self.parse_expr_bp(26);
                Pattern::Literal(Box::new(lit))
            }
            _ => {
                let tok = self.advance();
                self.error_at(
                    tok.span,
                    format!("expected pattern, found {}", tok.kind.describe()),
                    None,
                );
                Pattern::Wildcard
            }
        }
    }
}

pub(super) fn expr_to_pattern(expr: Spanned<Expr>) -> Pattern {
    let span = expr.span;
    match expr.node {
        Expr::Ident(name) => {
            if name == "_" {
                Pattern::Wildcard
            } else {
                Pattern::Ident(name)
            }
        }
        Expr::Tuple(elems) => {
            Pattern::Tuple(elems.into_iter().map(expr_to_pattern).collect())
        }
        Expr::Index { base, index } => Pattern::Index {
            base: expr_base_name(&base.node),
            index,
        },
        Expr::Field { base, field } => Pattern::Field {
            base: expr_base_name(&base.node),
            field,
        },
        Expr::Call { callee, args, .. } => Pattern::Constructor {
            name: expr_base_name(&callee.node),
            args: args.into_iter().map(|a| expr_to_pattern(a.value)).collect(),
        },
        other => Pattern::Literal(Box::new(Spanned::new(other, span))),
    }
}

fn expr_base_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", expr_base_name(&base.node), field),
        Expr::Index { base, .. } => format!("{}[]", expr_base_name(&base.node)),
        _ => String::new(),
    }
}
