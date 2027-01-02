use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;
use super::attrs::is_file_allow_attr;

impl<'a> Parser<'a> {
    // ------------------------------------------------------------------
    // Top-level
    // ------------------------------------------------------------------

    pub(super) fn parse_source_file(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.is_eof() && !self.nesting_limit_hit {
            if matches!(self.peek().kind, TokenKind::Dedent) {
                self.advance();
                continue;
            }
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(decl) = self.parse_top_decl() {
                items.push(decl);
                self.require_stmt_terminator(errs_before);
            } else {
                self.eat_stmt_end();
            }
            if self.pos == before && !self.is_eof() && !self.nesting_limit_hit {
                let tok = self.advance();
                self.error_at(
                    tok.span,
                    format!("unexpected token {}", tok.kind.describe()),
                    None,
                );
            }
        }
        items
    }

    fn parse_top_decl(&mut self) -> Option<Spanned<TopDecl>> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "declaration") {
            return None;
        }
        let res = self.parse_top_decl_inner();
        self.leave_nesting();
        res
    }

    fn parse_top_decl_inner(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if !attrs.is_empty() {
            self.skip_newlines();
        }

        // Check hard keywords first.
        match &self.peek().kind {
            TokenKind::Import if attrs.is_empty() || attrs.iter().all(is_file_allow_attr) => {
                return self.parse_import_decl(start);
            }
            TokenKind::Module => return self.parse_module_decl(attrs, start),
            TokenKind::Fn => return self.parse_fn_decl(attrs, start),
            _ => {}
        }

        // Check contextual top-level declaration keywords (only when syntactically starting a decl).
        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            match kw.as_str() {
                "level"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.looks_like_level_decl() =>
                {
                    return self.parse_level_decl(start);
                }
                "secparam"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_secparam_decl(start);
                }
                "const"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_const_decl(start);
                }
                "field"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1)
                        && matches!(self.peek_at(2).kind, TokenKind::Eq) =>
                {
                    return self.parse_field_decl(start);
                }
                "type"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_type_alias_decl(start);
                }
                "struct" if self.is_ident_at(1) => {
                    return self.parse_struct_decl(attrs, start);
                }
                "enum" if self.is_ident_at(1) => {
                    return self.parse_enum_decl(attrs, start);
                }
                "algebra" if self.is_ident_at(1) => {
                    return self.parse_algebra_decl(attrs, start);
                }
                "sbox" if self.is_ident_at(1) => {
                    return self.parse_sbox_decl(attrs, start);
                }
                "scheme" if self.is_ident_at(1) => {
                    return self.parse_scheme_decl(attrs, start);
                }
                "impl" if self.is_ident_at(1) => {
                    return self.parse_impl_decl(attrs, start);
                }
                "stub" if self.is_ident_at(1) => {
                    return self.parse_stub_decl(attrs, start);
                }
                "oracle" if self.is_ident_at(1) => {
                    return self.parse_oracle_decl(attrs, start);
                }
                "assumption" if self.is_ident_at(1) => {
                    return self.parse_assumption_decl(attrs, start);
                }
                "reduction" if self.is_ident_at(1) => {
                    return self.parse_reduction_decl(attrs, start);
                }
                "functionality" if self.is_ident_at(1) => {
                    return self.parse_functionality_decl(attrs, start);
                }
                "protocol" if self.is_ident_at(1) => {
                    return self.parse_protocol_decl(attrs, start);
                }
                "zk_tx" | "contract" if self.is_ident_at(1) => {
                    return self.parse_zk_tx_decl(attrs, start);
                }
                "game" if self.is_ident_at(1) => {
                    return self.parse_game_decl(attrs, start);
                }
                "simulator" if self.is_ident_at(1) => {
                    return self.parse_simulator_decl(attrs, start);
                }
                "scenario" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_scenario_decl(attrs, start);
                }
                "detector" if self.is_ident_at(1) => {
                    return self.parse_detector_decl(attrs, start);
                }
                "attack_model" if self.is_ident_at(1) => {
                    return self.parse_attack_model_decl(attrs, start);
                }
                "test" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_test_decl(attrs, start);
                }
                "property" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_property_decl(attrs, start);
                }
                "bench"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Str(_) | TokenKind::Colon | TokenKind::LBrace
                    ) =>
                {
                    return self.parse_bench_decl(attrs, start);
                }
                "sketch" if self.is_ident_at(1) => {
                    return self.parse_sketch_decl(attrs, start);
                }
                "lemma" if self.is_ident_at(1) => {
                    return self.parse_lemma_decl(attrs, start);
                }
                "theorem" if self.is_ident_at(1) => {
                    return self.parse_theorem_decl(attrs, start);
                }
                "refine" if attrs.is_empty() && self.is_ident_at(1) => {
                    return self.parse_refine_decl(start);
                }
                _ => {}
            }
        }

        if !attrs.is_empty() {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "expected declaration after attribute, found {}",
                    tok.kind.describe()
                ),
                None,
            );
            return None;
        }

        let stmt = self.parse_stmt()?;
        let span = stmt.span;
        Some(Spanned::new(TopDecl::Stmt(stmt.node), span))
    }

    pub(super) fn is_ident_at(&self, offset: usize) -> bool {
        matches!(self.peek_at(offset).kind, TokenKind::Ident(_))
    }

    fn looks_like_level_decl(&self) -> bool {
        self.looks_like_level_decl_at(0)
    }

    fn looks_like_level_decl_at(&self, offset: usize) -> bool {
        matches!(&self.peek_at(offset + 1).kind, TokenKind::Ident(_))
            && matches!(
                self.peek_at(offset + 2).kind,
                TokenKind::Newline
                    | TokenKind::Semicolon
                    | TokenKind::Dedent
                    | TokenKind::RBrace
                    | TokenKind::Eof
            )
    }

    pub(super) fn is_decl_head_at(&self, offset: usize) -> bool {
        match &self.peek_at(offset).kind {
            TokenKind::Module | TokenKind::Fn | TokenKind::Import | TokenKind::At => true,
            TokenKind::Ident(kw) => match kw.as_str() {
                "level" => self.looks_like_level_decl_at(offset),
                "const" | "secparam" | "type" | "reduction" => self.is_ident_at(offset + 1),
                "field" => {
                    self.is_ident_at(offset + 1)
                        && matches!(self.peek_at(offset + 2).kind, TokenKind::Eq)
                }
                "struct"
                | "enum"
                | "algebra"
                | "sbox"
                | "scheme"
                | "impl"
                | "stub"
                | "oracle"
                | "assumption"
                | "functionality"
                | "protocol"
                | "zk_tx"
                | "contract"
                | "game"
                | "simulator"
                | "scenario"
                | "detector"
                | "attack_model"
                | "test"
                | "property"
                | "bench"
                | "sketch"
                | "lemma"
                | "theorem" => true,
                _ => false,
            },
            _ => false,
        }
    }

    fn parse_level_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'level'
        let tok = self.expect_ident("rigor level (L0..L3)")?;
        let level = match tok.node.as_str() {
            "L0" => Level::L0,
            "L1" => Level::L1,
            "L2" => Level::L2,
            "L3" => Level::L3,
            other => {
                self.error_at(
                    tok.span,
                    format!("invalid level '{other}'"),
                    Some("expected L0, L1, L2, or L3".to_string()),
                );
                Level::L1
            }
        };
        Some(Spanned::new(TopDecl::Level(level), start.merge(tok.span)))
    }

    fn parse_import_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'import'
        let mut items = Vec::new();
        loop {
            let mut path = Vec::new();
            let mut group = Vec::new();
            let mut alias = None;

            let first = self.expect_ident("module path")?;
            path.push(first.node);
            while self.eat(&TokenKind::Dot).is_some() {
                if self.eat(&TokenKind::LBrace).is_some() {
                    let open_span = self.prev_span();
                    let errs_before = self.errors.len();
                    while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                        if let Some(id) = self.expect_ident("imported item") {
                            group.push(id.node);
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let close_span = self
                        .expect(TokenKind::RBrace, "'}'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());
                    if group.is_empty() && self.errors.len() == errs_before {
                        self.error_at(
                            open_span.merge(close_span),
                            "empty import group `{}`".to_string(),
                            Some(
                                "List at least one symbol inside `{...}` or remove the brace group."
                                    .to_string(),
                            ),
                        );
                    }
                    break;
                } else if let Some(seg) = self.eat_field_name() {
                    path.push(seg.node);
                } else {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected identifier or '{{' after '.', found {}", tok.kind.describe()),
                        None,
                    );
                    break;
                }
            }
            if group.is_empty() && self.eat_kw("as").is_some() {
                alias = self.expect_ident("import alias").map(|s| s.node);
            }
            items.push(ImportItem { path, group, alias });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Some(Spanned::new(
            TopDecl::Import(items),
            start.merge(self.prev_span()),
        ))
    }

    fn parse_module_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'module'
        let name = self.expect_ident("module name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let body = self.parse_top_decl_block();
        Some(Spanned::new(
            TopDecl::Module {
                attrs,
                name,
                params,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_top_decl_block(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(d) = self.parse_top_decl() {
                    items.push(d);
                    self.require_stmt_terminator(errs_before);
                } else {
                    while self.eat(&TokenKind::Semicolon).is_some() {}
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return items;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return items;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(d) = self.parse_top_decl() {
                        items.push(d);
                        self.require_stmt_terminator(errs_before);
                    } else {
                        self.eat_stmt_end();
                    }
                    if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                        if self.errors.len() == errs_before {
                            let tok = self.peek().clone();
                            self.error_at(
                                tok.span,
                                format!("unexpected token {}", tok.kind.describe()),
                                Some("Expected a statement; remove this token or fix the syntax.".to_string()),
                            );
                        }
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(d) = self.parse_top_decl() {
                    items.push(d);
                }
                if !self.finish_inline_stmt(errs_before, false) {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        items
    }
}
