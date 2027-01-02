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
                    if let Some(p) = pats.pop() {
                        p
                    } else {
                        Pattern::Tuple(pats)
                    }
                } else {
                    Pattern::Tuple(pats)
                }
            }
            TokenKind::Ident(name) => {
                let _ = self.advance().span;
                if name == "_" {
                    Pattern::Wildcard
                } else if self.check(&TokenKind::Dot) || self.check(&TokenKind::LBracket) {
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
                    if parts.len() > 1 && self.eat(&TokenKind::LParen).is_some() {
                        let args = self.parse_pattern_args();
                        Pattern::Constructor {
                            name: parts.join("."),
                            args,
                        }
                    } else if !self.check(&TokenKind::LBracket) {
                        if parts.len() == 1 {
                            Pattern::Ident(parts.pop().unwrap_or_default())
                        } else {
                            let field = parts.pop().unwrap_or_default();
                            let base = parts.join(".");
                            Pattern::Field { base, field }
                        }
                    } else {
                        let mut parts_iter = parts.into_iter();
                        let root = parts_iter.next().unwrap_or_default();
                        let mut steps: Vec<PlaceStep> =
                            parts_iter.map(PlaceStep::Field).collect();
                        while !self.nesting_limit_hit {
                            if self.eat(&TokenKind::LBracket).is_some() {
                                let index = self.parse_expr();
                                self.expect(TokenKind::RBracket, "']'");
                                steps.push(PlaceStep::Index(Box::new(index)));
                            } else if self.eat(&TokenKind::Dot).is_some() {
                                if let Some(seg) = self.eat_field_name() {
                                    steps.push(PlaceStep::Field(seg.node));
                                } else {
                                    let tok = self.peek().clone();
                                    self.error_at(
                                        tok.span,
                                        format!(
                                            "expected field name after '.', found {}",
                                            tok.kind.describe()
                                        ),
                                        None,
                                    );
                                    break;
                                }
                            } else {
                                break;
                            }
                        }
                        if steps.len() == 1 {
                            match steps.pop() {
                                Some(PlaceStep::Index(index)) => {
                                    Pattern::Index { base: root, index }
                                }
                                Some(PlaceStep::Field(field)) => {
                                    Pattern::Field { base: root, field }
                                }
                                None => Pattern::Ident(root),
                            }
                        } else {
                            Pattern::Place { root, steps }
                        }
                    }
                } else if self.eat(&TokenKind::LParen).is_some() {
                    let args = self.parse_pattern_args();
                    Pattern::Constructor { name, args }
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
        Expr::Index { base, index } => {
            if let Some((root, mut steps)) = extract_place_path(base.as_ref().clone()) {
                if steps.is_empty() {
                    Pattern::Index { base: root, index }
                } else {
                    steps.push(PlaceStep::Index(index));
                    Pattern::Place { root, steps }
                }
            } else {
                Pattern::Literal(Box::new(Spanned::new(Expr::Index { base, index }, span)))
            }
        }
        Expr::Field { base, field } => {
            if let Some((root, mut steps)) = extract_place_path(base.as_ref().clone()) {
                if steps.is_empty() {
                    Pattern::Field { base: root, field }
                } else {
                    steps.push(PlaceStep::Field(field));
                    Pattern::Place { root, steps }
                }
            } else {
                Pattern::Literal(Box::new(Spanned::new(Expr::Field { base, field }, span)))
            }
        }
        Expr::Call { callee, args, using } => {
            if let Some(name) = extract_dotted_name(&callee.node) {
                Pattern::Constructor {
                    name,
                    args: args.into_iter().map(|a| expr_to_pattern(a.value)).collect(),
                }
            } else {
                Pattern::Literal(Box::new(Spanned::new(
                    Expr::Call { callee, using, args },
                    span,
                )))
            }
        }
        other => Pattern::Literal(Box::new(Spanned::new(other, span))),
    }
}

fn extract_place_path(expr: Spanned<Expr>) -> Option<(String, Vec<PlaceStep>)> {
    let mut steps = Vec::new();
    let mut cur = expr;
    loop {
        match cur.node {
            Expr::Ident(name) => {
                steps.reverse();
                return Some((name, steps));
            }
            Expr::Index { base, index } => {
                steps.push(PlaceStep::Index(index));
                cur = *base;
            }
            Expr::Field { base, field } => {
                steps.push(PlaceStep::Field(field));
                cur = *base;
            }
            _ => return None,
        }
    }
}

fn extract_dotted_name(expr: &Expr) -> Option<String> {
    let mut parts = Vec::new();
    let mut cur = expr;
    loop {
        match cur {
            Expr::Ident(s) => {
                parts.push(s.as_str());
                parts.reverse();
                return Some(parts.join("."));
            }
            Expr::Field { base, field } => {
                parts.push(field.as_str());
                cur = &base.node;
            }
            _ => return None,
        }
    }
}
