use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_test_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'test'
        let name = match self.expect(TokenKind::Str(String::new()), "test name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Test { attrs, name, body },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_property_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'property'
        let name = match self.expect(TokenKind::Str(String::new()), "property name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        let mut trials = 1000usize;
        if self.eat(&TokenKind::LParen).is_some() {
            let (_, args) = self.parse_call_args_inner();
            self.expect(TokenKind::RParen, "')'");
            let mut seen_trials = false;
            for arg in args {
                match arg.name.as_deref() {
                    Some("trials") => {
                        if seen_trials {
                            self.error_at(
                                arg.value.span,
                                "duplicate `trials` argument in property declaration".to_string(),
                                Some("Specify `trials = <positive integer>` once.".to_string()),
                            );
                            continue;
                        }
                        seen_trials = true;
                        match &arg.value.node {
                            Expr::Int(v) if *v > 0 => {
                                match usize::try_from(*v) {
                                    Ok(n) => trials = n,
                                    Err(_) => self.error_at(
                                        arg.value.span,
                                        format!("property `trials` value {v} is too large"),
                                        Some("Use a positive integer trial count that fits in usize.".to_string()),
                                    ),
                                }
                            }
                            Expr::Int(v) => {
                                self.error_at(
                                    arg.value.span,
                                    format!("property `trials` must be a positive integer, got {v}"),
                                    Some("Use `trials = <positive integer>` (e.g. `trials = 1000`).".to_string()),
                                );
                            }
                            _ => {
                                self.error_at(
                                    arg.value.span,
                                    "property `trials` must be a positive integer literal".to_string(),
                                    Some("Use `trials = <positive integer>` (e.g. `trials = 1000`).".to_string()),
                                );
                            }
                        }
                    }
                    Some(other) => {
                        self.error_at(
                            arg.value.span,
                            format!("unknown property argument `{other}`"),
                            Some("The only supported `property` argument is `trials = <positive integer>`.".to_string()),
                        );
                    }
                    None => {
                        self.error_at(
                            arg.value.span,
                            "unexpected positional argument in property declaration".to_string(),
                            Some("Use named argument `trials = <positive integer>`.".to_string()),
                        );
                    }
                }
            }
        }
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Property {
                attrs,
                name,
                trials,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_bench_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'bench'
        let name = if let TokenKind::Str(s) = self.peek().kind.clone() {
            self.advance();
            Some(s)
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Bench { attrs, name, body },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_fn_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'fn'
        let name = if matches!(self.peek().kind, TokenKind::Verify) {
            self.advance();
            "verify".to_string()
        } else {
            self.expect_ident("function name")?.node
        };
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        if self.looks_like_type_attr_bracket() {
            attrs.extend(self.parse_inline_bracket_attrs());
        }
        // Optional `! EffectRow`
        if self.eat(&TokenKind::Bang).is_some() {
            if self.eat(&TokenKind::LBrace).is_some() {
                while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
                self.expect(TokenKind::RBrace, "'}'");
            } else {
                let _ = self.parse_dot_path();
            }
        }
        // Optional `@ Cost { key: expr, ... }`
        let cost = if self.eat(&TokenKind::At).is_some() {
            Some(self.parse_cost_spec())
        } else {
            None
        };
        // Optional `decreases Expr`
        let decreases = if self.eat_kw("decreases").is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                cost,
                decreases,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn skip_balanced_braces(&mut self) {
        if self.eat(&TokenKind::LBrace).is_none() {
            return;
        }
        let mut depth = 1usize;
        while depth > 0 && !self.is_eof() {
            match self.advance().kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
        }
    }

    fn parse_cost_spec(&mut self) -> CostSpec {
        let start_tok = self.peek().clone();
        if !self.eat_kw("Cost").is_some() {
            self.error_at(
                start_tok.span,
                format!(
                    "expected `Cost` after `@`, found {}",
                    start_tok.kind.describe()
                ),
                Some("Write `@ Cost { time: O(n), ... }`.".to_string()),
            );
            // Recover to the next header delimiter so parsing can continue.
            while !self.check(&TokenKind::Colon)
                && !self.check(&TokenKind::LBrace)
                && !self.check_kw("decreases")
                && !self.is_eof()
            {
                self.advance();
            }
            return CostSpec::default();
        }
        if self.eat(&TokenKind::LBrace).is_none() {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "expected `{{` after `@ Cost`, found {}",
                    tok.kind.describe()
                ),
                Some("Write `@ Cost { time: O(n) }` with at least one cost axis.".to_string()),
            );
            while !self.check(&TokenKind::Colon)
                && !self.check_kw("decreases")
                && !matches!(self.peek().kind, TokenKind::LBrace | TokenKind::Newline | TokenKind::Eof)
            {
                self.advance();
            }
            return CostSpec::default();
        }
        let mut spec = CostSpec::default();
        let mut seen_keys = std::collections::BTreeSet::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
            let before = self.pos;
            let key_tok = match self.peek().kind.clone() {
                TokenKind::Ident(s) => {
                    let tok = self.advance();
                    (s, tok.span)
                }
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!(
                            "expected cost axis (`time`, `rounds`, `queries`, `space`, `comm_bits`), found {}",
                            tok.kind.describe()
                        ),
                        None,
                    );
                    // Consume until comma/rbrace to avoid an infinite loop.
                    while !self.check(&TokenKind::Comma)
                        && !self.check(&TokenKind::RBrace)
                        && !self.is_eof()
                    {
                        self.advance();
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                    continue;
                }
            };
            let (key, key_span) = key_tok;
            if !matches!(
                key.as_str(),
                "time" | "rounds" | "queries" | "space" | "comm_bits"
            ) {
                self.error_at(
                    key_span,
                    format!("unknown cost axis `{key}`"),
                    Some("Allowed cost axes are: time, rounds, queries, space, comm_bits.".to_string()),
                );
            } else if !seen_keys.insert(key.clone()) {
                self.error_at(
                    key_span,
                    format!("duplicate cost axis `{key}`"),
                    Some("Specify each cost axis at most once.".to_string()),
                );
            }
            if self.eat(&TokenKind::Colon).is_none() {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    format!("expected `:` after cost axis `{key}`, found {}", tok.kind.describe()),
                    Some("Use `time: O(n)` syntax.".to_string()),
                );
            }
            let value = self.parse_expr();
            match key.as_str() {
                "time" => spec.time = Some(value),
                "rounds" => spec.rounds = Some(value),
                "queries" => spec.queries = Some(value),
                "space" => spec.space = Some(value),
                "comm_bits" => spec.comm_bits = Some(value),
                _ => {}
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
            if self.pos == before && !self.check(&TokenKind::RBrace) && !self.is_eof() {
                self.advance();
            }
        }
        self.expect(TokenKind::RBrace, "'}'");
        spec
    }
}
