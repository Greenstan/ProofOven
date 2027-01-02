use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;
use super::attrs::is_file_allow_attr;

impl<'a> Parser<'a> {
    pub(super) fn parse_scheme_body(&mut self) -> Vec<Spanned<TopDecl>> {
        if self.eat(&TokenKind::LBrace).is_some() {
            let mut items = Vec::new();
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                while matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::Semicolon | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                if self.check(&TokenKind::RBrace) || self.is_eof() {
                    break;
                }
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(member) = self.parse_scheme_member() {
                    items.push(member);
                    self.require_scheme_member_terminator(errs_before);
                } else {
                    while matches!(self.peek().kind, TokenKind::Semicolon | TokenKind::Newline) {
                        self.advance();
                    }
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return items;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return Vec::new();
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                return self.parse_indented_scheme_members();
            }
            return Vec::new();
        }

        let mut items = Vec::new();
        while !self.at_line_end() && !self.nesting_limit_hit {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(member) = self.parse_scheme_member() {
                items.push(member);
            }
            if !self.finish_inline_scheme_member(errs_before) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        items
    }

    pub(super) fn parse_indented_scheme_members(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
            self.skip_newlines();
            if self.check(&TokenKind::Dedent) || self.is_eof() {
                break;
            }
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(member) = self.parse_scheme_member() {
                items.push(member);
                self.require_scheme_member_terminator(errs_before);
            } else {
                self.eat_stmt_end();
            }
            if self.pos == before && !self.check(&TokenKind::Dedent) && !self.is_eof() {
                self.advance();
            }
        }
        self.eat(&TokenKind::Dedent);
        items
    }

    fn require_scheme_member_terminator(&mut self, errs_before: usize) {
        if self.at_line_end() {
            self.eat_stmt_end();
            return;
        }
        let prev_terminated = matches!(
            self.prev_kind(),
            Some(TokenKind::Dedent | TokenKind::Newline | TokenKind::Semicolon)
        );
        let crossed_line = self.pos > 0 && self.prev_span().line < self.peek().span.line;
        if prev_terminated || crossed_line {
            self.eat_stmt_end();
            return;
        }
        if self.errors.len() == errs_before {
            let tok = self.peek().clone();
            self.error_code_at(
                "E_SCHEME_INVALID_MEMBER",
                tok.span,
                format!(
                    "expected newline or ';' after scheme member, found {}",
                    tok.kind.describe()
                ),
                Some(
                    "Place each scheme member on its own line or separate members with ';'."
                        .to_string(),
                ),
            );
        }
        self.skip_invalid_scheme_member();
    }

    fn finish_inline_scheme_member(&mut self, errs_before: usize) -> bool {
        if self.eat(&TokenKind::Semicolon).is_some() {
            return true;
        }
        if self.at_line_end() {
            return false;
        }
        let prev_terminated = matches!(
            self.prev_kind(),
            Some(TokenKind::Dedent | TokenKind::Newline | TokenKind::Semicolon)
        );
        let crossed_line = self.pos > 0 && self.prev_span().line < self.peek().span.line;
        if prev_terminated || crossed_line {
            return false;
        }
        if self.errors.len() == errs_before {
            let tok = self.peek().clone();
            self.error_code_at(
                "E_SCHEME_INVALID_MEMBER",
                tok.span,
                format!(
                    "expected newline or ';' after scheme member, found {}",
                    tok.kind.describe()
                ),
                Some(
                    "Place each scheme member on its own line or separate members with ';'."
                        .to_string(),
                ),
            );
        }
        self.skip_invalid_scheme_member();
        false
    }

    fn looks_like_shorthand_scheme_method(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_))
            || !matches!(self.peek_at(1).kind, TokenKind::LParen)
        {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        return matches!(
                            self.peek_at(i).kind,
                            TokenKind::Arrow | TokenKind::Colon | TokenKind::LBrace
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_scheme_member(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if !attrs.is_empty() {
            self.skip_newlines();
            if self.check(&TokenKind::Dedent) || self.check(&TokenKind::RBrace) || self.is_eof() {
                let tok = self.peek().clone();
                self.error_code_at(
                    "E_SCHEME_INVALID_MEMBER",
                    tok.span,
                    format!(
                        "expected scheme member after attribute, found {}",
                        tok.kind.describe()
                    ),
                    Some(
                        "Scheme members must be `fn`, shorthand methods `name(...) -> T:`, aliases `name = expr`, `const`, `type`, `test`, or `property`."
                            .to_string(),
                    ),
                );
                return None;
            }
        }

        // `fn ...` -> TopDecl::Fn
        if matches!(self.peek().kind, TokenKind::Fn) {
            return self.parse_fn_decl(attrs, start);
        }

        // Shorthand `verify(...) -> Bool:` method head inside a `scheme` (Sig/MAC contract).
        if matches!(self.peek().kind, TokenKind::Verify)
            && matches!(self.peek_at(1).kind, TokenKind::LParen)
        {
            self.advance(); // 'verify'
            let params = self.parse_param_list();
            let ret = if self.eat(&TokenKind::Arrow).is_some() {
                Some(self.parse_type())
            } else {
                None
            };
            let body = self.parse_stmt_block();
            return Some(Spanned::new(
                TopDecl::Fn {
                    attrs,
                    name: "verify".to_string(),
                    params,
                    ret,
                    cost: None,
                    decreases: None,
                    body,
                },
                start.merge(self.prev_span()),
            ));
        }

        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            match kw.as_str() {
                "const"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_const_decl(start);
                }
                "type"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_type_alias_decl(start);
                }
                "test" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_test_decl(attrs, start);
                }
                "property" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_property_decl(attrs, start);
                }
                _ => {}
            }

            // Shorthand method: `Ident '(' ParamList ')' ('->' Type)? (':' | '{') Block`
            if self.looks_like_shorthand_scheme_method() {
                let name = self.expect_ident("method name")?.node;
                let params = self.parse_param_list();
                let ret = if self.eat(&TokenKind::Arrow).is_some() {
                    Some(self.parse_type())
                } else {
                    None
                };
                let body = self.parse_stmt_block();
                return Some(Spanned::new(
                    TopDecl::Fn {
                        attrs,
                        name,
                        params,
                        ret,
                        cost: None,
                        decreases: None,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }

            // Alias / derived member: `Ident '=' Expr` (bare identifier LHS ONLY)
            if matches!(self.peek_at(1).kind, TokenKind::Eq) {
                let name = self.expect_ident("member name")?.node;
                self.advance(); // '='
                let value = self.parse_expr();
                return Some(Spanned::new(
                    TopDecl::SchemeAlias { attrs, name, value },
                    start.merge(self.prev_span()),
                ));
            }
        }

        let tok = self.peek().clone();
        self.error_code_at(
            "E_SCHEME_INVALID_MEMBER",
            tok.span,
            format!(
                "invalid scheme member starting with {}",
                tok.kind.describe()
            ),
            Some(
                "Allowed scheme members are `fn` declarations, shorthand methods `name(...) -> T: ...`, bare-identifier aliases `name = expr`, `const`, `type`, `test`, and `property`."
                    .to_string(),
            ),
        );
        self.skip_invalid_scheme_member();
        None
    }

    fn skip_invalid_scheme_member(&mut self) {
        if self.in_braced_block {
            let invalid_line = self.peek().span.line;
            while !self.is_eof() {
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                if self.check(&TokenKind::Semicolon) {
                    self.advance();
                    break;
                }
                if self.peek().span.line > invalid_line {
                    break;
                }
                if self.check(&TokenKind::LBrace) {
                    self.skip_balanced_braces();
                    if self.eat(&TokenKind::Semicolon).is_some() {
                        break;
                    }
                    break;
                }
                self.advance();
            }
            return;
        }

        if self.eat(&TokenKind::Indent).is_some() {
            let mut depth = 1usize;
            while depth > 0 && !self.is_eof() {
                match self.advance().kind {
                    TokenKind::Indent => depth += 1,
                    TokenKind::Dedent => depth -= 1,
                    _ => {}
                }
            }
            return;
        }

        while !self.is_eof() {
            match self.peek().kind {
                TokenKind::Dedent | TokenKind::RBrace => break,
                TokenKind::Semicolon => {
                    self.advance();
                    break;
                }
                TokenKind::Newline => {
                    self.advance();
                    if self.eat(&TokenKind::Indent).is_some() {
                        let mut depth = 1usize;
                        while depth > 0 && !self.is_eof() {
                            match self.advance().kind {
                                TokenKind::Indent => depth += 1,
                                TokenKind::Dedent => depth -= 1,
                                _ => {}
                            }
                        }
                    }
                    break;
                }
                TokenKind::LBrace => {
                    self.skip_balanced_braces();
                }
                _ => {
                    self.advance();
                }
            }
        }
    }
}
