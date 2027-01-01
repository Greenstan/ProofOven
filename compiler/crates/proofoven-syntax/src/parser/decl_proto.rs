use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_protocol_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'protocol'
        let name = self.expect_ident("protocol name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };

        let mut parties = Vec::new();
        let mut realizes = None;
        let mut requires = Vec::new();
        let mut assuming = Vec::new();
        let mut threat = None;
        let mut oracles = Vec::new();
        let mut channels: Vec<Spanned<String>> = Vec::new();
        let mut seen_clauses: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let prev_cohorts = std::mem::take(&mut self.pending_cohorts);

        // Parse header clauses (optionally indented above a lone ':' line, or inline).
        let mut entered_header_indent = false;
        self.eat(&TokenKind::Newline);
        if self.is_proto_header_at(0) {
            // inline or same-level header clauses
        } else if matches!(self.peek().kind, TokenKind::Indent) && self.is_proto_header_at(1) {
            self.advance();
            entered_header_indent = true;
        }

        while self.is_proto_header_at(0) {
            let clause_span = self.peek().span;
            let kw = match &self.peek().kind {
                TokenKind::Ident(s) => s.clone(),
                _ => break,
            };
            self.advance();
            if !seen_clauses.insert(kw.clone()) {
                self.error_at(
                    clause_span,
                    format!("duplicate `{kw}` clause in protocol '{name}' header"),
                    Some("Declare each protocol header clause at most once; combine comma-separated lists instead.".to_string()),
                );
            }
            match kw.as_str() {
                "parties" => {
                    self.eat(&TokenKind::Colon);
                    self.parse_party_ident_list(&mut parties);
                }
                "realizes" => {
                    if self.at_line_end()
                        || self.check(&TokenKind::Colon)
                        || self.check(&TokenKind::LBrace)
                    {
                        self.error_at(
                            clause_span,
                            format!("`realizes` clause in protocol '{name}' requires a functionality name"),
                            Some("Write `realizes <Functionality>` on the same line before `:`.".to_string()),
                        );
                    } else {
                        realizes = Some(self.parse_expr());
                    }
                }
                "requires" => loop {
                    requires.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "assuming" => loop {
                    assuming.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "threat" => {
                    self.eat(&TokenKind::Colon);
                    threat = Some(self.consume_threat_text());
                }
                "oracles" => loop {
                    if let Some(oname) = self.expect_ident("oracle name") {
                        self.expect(TokenKind::Colon, "':'");
                        let expr = self.parse_expr();
                        oracles.push((oname.node, expr));
                    } else {
                        break;
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "channels" => {
                    let text = self.consume_line_text();
                    let span = clause_span.merge(self.prev_span());
                    channels.push(Spanned::new(text, span));
                }
                _ => break,
            }
            self.eat_stmt_end();
        }

        if entered_header_indent {
            self.eat(&TokenKind::Dedent);
        }

        let body = self.parse_protocol_body(
            &mut threat,
            &mut parties,
            &mut realizes,
            &mut requires,
            &mut assuming,
            &mut seen_clauses,
        );
        let cohorts = std::mem::replace(&mut self.pending_cohorts, prev_cohorts);
        Some(Spanned::new(
            TopDecl::Protocol {
                attrs,
                name,
                params,
                parties,
                realizes,
                requires,
                assuming,
                threat,
                oracles,
                channels,
                body,
                cohorts,
            },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_party_ident_list(&mut self, parties: &mut Vec<String>) {
        let bracketed = self.eat(&TokenKind::LBracket).is_some();
        while !self.is_eof() {
            if bracketed {
                if self.check(&TokenKind::RBracket) {
                    break;
                }
            } else if self.at_line_end()
                || self.check(&TokenKind::Colon)
                || self.check(&TokenKind::LBrace)
            {
                break;
            }
            if let Some(id) = self.expect_ident("party name") {
                parties.push(id.node);
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        if bracketed {
            self.expect(TokenKind::RBracket, "']'");
        }
    }

    fn is_proto_header_at(&self, offset: usize) -> bool {
        matches!(
            &self.peek_at(offset).kind,
            TokenKind::Ident(s)
                if matches!(
                    s.as_str(),
                    "parties" | "realizes" | "requires" | "assuming" | "threat" | "oracles" | "channels"
                )
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_protocol_body(
        &mut self,
        threat: &mut Option<String>,
        parties: &mut Vec<String>,
        realizes: &mut Option<Spanned<Expr>>,
        requires: &mut Vec<Spanned<Expr>>,
        assuming: &mut Vec<Spanned<Expr>>,
        seen_clauses: &mut std::collections::BTreeSet<String>,
    ) -> Vec<Spanned<ProtoStmt>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev_braced = self.in_braced_block;
            let prev_proto = self.in_proto_block;
            self.in_braced_block = true;
            self.in_proto_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if self.try_parse_inline_proto_clause(
                    threat,
                    parties,
                    realizes,
                    requires,
                    assuming,
                    seen_clauses,
                ) {
                    self.require_stmt_terminator(errs_before);
                    continue;
                }
                if let Some(ps) = self.parse_proto_stmt() {
                    items.push(ps);
                    self.require_stmt_terminator(errs_before);
                } else {
                    self.eat_stmt_end();
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev_braced;
            self.in_proto_block = prev_proto;
            self.expect(TokenKind::RBrace, "'}'");
            return items;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return items;
        }
        let prev_proto = self.in_proto_block;
        self.in_proto_block = true;
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if self.try_parse_inline_proto_clause(
                        threat,
                        parties,
                        realizes,
                        requires,
                        assuming,
                        seen_clauses,
                    ) {
                        self.require_stmt_terminator(errs_before);
                        continue;
                    }
                    if let Some(ps) = self.parse_proto_stmt() {
                        items.push(ps);
                        self.require_stmt_terminator(errs_before);
                    } else {
                        self.eat_stmt_end();
                    }
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if self.try_parse_inline_proto_clause(
                    threat,
                    parties,
                    realizes,
                    requires,
                    assuming,
                    seen_clauses,
                ) {
                    if !self.finish_inline_stmt(errs_before, false) {
                        break;
                    }
                    continue;
                }
                if let Some(ps) = self.parse_proto_stmt() {
                    items.push(ps);
                }
                if !self.finish_inline_stmt(errs_before, false) {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        self.in_proto_block = prev_proto;
        items
    }

    #[allow(clippy::too_many_arguments)]
    fn try_parse_inline_proto_clause(
        &mut self,
        threat: &mut Option<String>,
        parties: &mut Vec<String>,
        realizes: &mut Option<Spanned<Expr>>,
        requires: &mut Vec<Spanned<Expr>>,
        assuming: &mut Vec<Spanned<Expr>>,
        seen_clauses: &mut std::collections::BTreeSet<String>,
    ) -> bool {
        if self.try_parse_inline_parties(parties, seen_clauses) {
            return true;
        }
        if self.try_parse_inline_threat(threat, seen_clauses) {
            return true;
        }
        if self.check_kw("threat")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'threat'
            if !seen_clauses.insert("threat".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `threat` clause in protocol".to_string(),
                    Some("Declare `threat` at most once per protocol.".to_string()),
                );
            }
            *threat = Some(self.consume_threat_text());
            return true;
        }
        if self.check_kw("realizes")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'realizes'
            if !seen_clauses.insert("realizes".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `realizes` clause in protocol".to_string(),
                    Some("Declare `realizes` at most once per protocol.".to_string()),
                );
            }
            *realizes = Some(self.parse_expr());
            return true;
        }
        if self.check_kw("requires")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'requires'
            if !seen_clauses.insert("requires".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `requires` clause in protocol".to_string(),
                    Some("Combine comma-separated items in a single `requires` clause.".to_string()),
                );
            }
            loop {
                requires.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            return true;
        }
        if self.check_kw("assuming")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'assuming'
            if !seen_clauses.insert("assuming".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `assuming` clause in protocol".to_string(),
                    Some("Combine comma-separated items in a single `assuming` clause.".to_string()),
                );
            }
            loop {
                assuming.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            return true;
        }
        false
    }

    fn try_parse_inline_parties(
        &mut self,
        parties: &mut Vec<String>,
        seen_clauses: &mut std::collections::BTreeSet<String>,
    ) -> bool {
        if self.check_kw("parties")
            && matches!(self.peek_at(1).kind, TokenKind::Colon)
            && !matches!(
                self.peek_at(2).kind,
                TokenKind::Newline | TokenKind::LBrace | TokenKind::Eof | TokenKind::Dedent
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'parties'
            self.advance(); // ':'
            if !seen_clauses.insert("parties".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `parties` clause in protocol".to_string(),
                    Some("Declare `parties:` at most once per protocol.".to_string()),
                );
            }
            self.parse_party_ident_list(parties);
            return true;
        }
        false
    }

    fn try_parse_inline_threat(
        &mut self,
        threat: &mut Option<String>,
        seen_clauses: &mut std::collections::BTreeSet<String>,
    ) -> bool {
        if self.check_kw("threat")
            && matches!(self.peek_at(1).kind, TokenKind::Colon)
            && !matches!(
                self.peek_at(2).kind,
                TokenKind::Newline | TokenKind::LBrace | TokenKind::Eof | TokenKind::Dedent
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'threat'
            self.advance(); // ':'
            if !seen_clauses.insert("threat".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `threat` clause in protocol".to_string(),
                    Some("Declare `threat:` at most once per protocol.".to_string()),
                );
            }
            *threat = Some(self.consume_threat_text());
            return true;
        }
        false
    }
}
