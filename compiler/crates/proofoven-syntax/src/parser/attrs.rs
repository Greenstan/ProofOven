use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn looks_like_type_attr_bracket(&self) -> bool {
        if !self.check(&TokenKind::LBracket) {
            return false;
        }
        // Adjacent `[...]` like `Byte[16]`, `Byte[n]`, or `Elem[*]` is always an array type.
        if self.peek().span.start == self.prev_span().end {
            return false;
        }
        // Empty `[]` or `[*]` is an unsized array type.
        if matches!(self.peek_at(1).kind, TokenKind::RBracket | TokenKind::Star) {
            return false;
        }
        let first_ident = match &self.peek_at(1).kind {
            TokenKind::Ident(s) => Some(s.as_str()),
            _ => None,
        };
        let mut depth = 0usize;
        let mut i = 0usize;
        let mut has_comma_or_eq = false;
        let mut has_pipe = false;
        let mut depth1_len = 0usize;
        while self.pos + i < self.tokens.len() {
            match &self.peek_at(i).kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                TokenKind::Comma | TokenKind::Eq if depth == 1 => {
                    has_comma_or_eq = true;
                }
                TokenKind::Pipe if depth == 1 => {
                    has_pipe = true;
                }
                TokenKind::Eof => return false,
                _ => {
                    if depth == 1 {
                        depth1_len += 1;
                    }
                }
            }
            i += 1;
        }
        if depth != 0 || has_pipe {
            return false;
        }
        if has_comma_or_eq {
            return true;
        }
        // Single whitespace-separated attribute like `Byte [constant_time]` or `Byte [device(gpu)]`.
        if let Some(name) = first_ident {
            if is_known_type_attr_name(name) {
                if depth1_len == 1
                    || (i >= 3
                        && matches!(self.peek_at(2).kind, TokenKind::LParen)
                        && matches!(self.peek_at(i - 1).kind, TokenKind::RParen))
                {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn looks_like_named_attr_bracket(&self) -> bool {
        if !self.check(&TokenKind::LBracket) {
            return false;
        }
        matches!(self.peek_at(1).kind, TokenKind::Ident(_))
            && matches!(self.peek_at(2).kind, TokenKind::Eq)
    }

    fn looks_like_bracket_attr(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::LBracket) {
            return false;
        }
        // Bracket attributes must start with an identifier (never a literal or nested list).
        if !matches!(self.peek_at(1).kind, TokenKind::Ident(_)) {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        while matches!(self.peek_at(i).kind, TokenKind::Newline) {
                            i += 1;
                        }
                        return self.is_decl_head_at(i)
                            || matches!(self.peek_at(i).kind, TokenKind::LBracket);
                    }
                }
                TokenKind::Pipe if depth == 1 => return false,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    /// Parse a bracket attribute list `[a, b(x), key = val]` and normalize every
    /// comma-separated item into an individual `Attr` with a real `name`.
    fn parse_bracket_attrs(&mut self) -> Vec<Attr> {
        if !self.check(&TokenKind::LBracket) {
            return Vec::new();
        }
        let open_span = self.advance().span; // '['
        let mut attrs = Vec::new();
        while !self.check(&TokenKind::RBracket) && !self.is_eof() {
            let item_start = self.peek().span;
            let arg = self.parse_single_call_arg();
            let item_span = item_start.merge(self.prev_span());
            match arg {
                CallArg {
                    name: Some(key),
                    value,
                } => {
                    attrs.push(Attr {
                        name: key,
                        args: vec![CallArg { name: None, value }],
                        span: item_span,
                    });
                }
                CallArg { name: None, value } => match value.node {
                    Expr::Ident(name) => {
                        attrs.push(Attr {
                            name,
                            args: Vec::new(),
                            span: value.span,
                        });
                    }
                    Expr::Call { callee, args, .. } => {
                        if let Expr::Ident(name) = callee.node {
                            attrs.push(Attr {
                                name,
                                args,
                                span: value.span,
                            });
                        } else {
                            self.error_at(
                                value.span,
                                "expected attribute identifier inside '[...]'".to_string(),
                                None,
                            );
                        }
                    }
                    _ => {
                        self.error_at(
                            value.span,
                            "expected attribute name, call, or 'key = value' inside '[...]'".to_string(),
                            None,
                        );
                    }
                },
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let _close_span = self
            .expect(TokenKind::RBracket, "']'")
            .map(|t| t.span)
            .unwrap_or(open_span);
        attrs
    }

    pub(super) fn parse_leading_attrs(&mut self) -> Vec<Attr> {
        let mut attrs = Vec::new();
        loop {
            if matches!(self.peek().kind, TokenKind::At) {
                let start = self.advance().span;
                if let Some(name) = self.expect_ident("attribute name") {
                    let args = if self.eat(&TokenKind::LParen).is_some() {
                        let (_, a) = self.parse_call_args_inner();
                        self.expect(TokenKind::RParen, "')'");
                        a
                    } else {
                        Vec::new()
                    };
                    let end = self.prev_span();
                    attrs.push(Attr {
                        name: name.node,
                        args,
                        span: start.merge(end),
                    });
                    self.skip_newlines();
                } else {
                    break;
                }
            } else if self.looks_like_bracket_attr() {
                attrs.extend(self.parse_bracket_attrs());
                self.skip_newlines();
            } else {
                break;
            }
        }
        attrs
    }

    pub(super) fn parse_inline_bracket_attrs(&mut self) -> Vec<Attr> {
        self.parse_bracket_attrs()
    }
}

pub(super) fn is_file_allow_attr(attr: &Attr) -> bool {
    attr.name == "allow"
}

fn is_known_type_attr_name(name: &str) -> bool {
    matches!(
        name,
        "constant_time"
            | "ct"
            | "secret"
            | "ddt"
            | "lat"
            | "device"
            | "allow"
            | "latex"
            | "circuit"
            | "zk"
            | "zk_circuit"
            | "r1cs"
            | "plonk"
            | "max_concurrency"
            | "concurrency"
            | "parallel_sessions"
            | "concurrent"
            | "ros_exposed"
            | "sequential"
            | "single_session"
            | "expected_iters"
            | "one_way"
            | "roles"
            | "correctness"
            | "auto_test"
            | "no_auto_test"
            | "inverse"
            | "seed"
    )
}
