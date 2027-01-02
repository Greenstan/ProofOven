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

        while self.is_proto_header_at(0) && !self.nesting_limit_hit {
            let clause_span = self.peek().span;
            let kw = match &self.peek().kind {
                TokenKind::Ident(s) => s.clone(),
                _ => break,
            };
            self.advance();
            let is_dup = !seen_clauses.insert(kw.clone());
            if is_dup {
                self.error_at(
                    clause_span,
                    format!("duplicate `{kw}` clause in protocol '{name}' header"),
                    Some("Declare each protocol header clause at most once; combine comma-separated lists instead.".to_string()),
                );
            }
            match kw.as_str() {
                "parties" => {
                    self.eat(&TokenKind::Colon);
                    if is_dup {
                        let mut scratch = Vec::new();
                        self.parse_party_ident_list(&mut scratch);
                    } else {
                        self.parse_party_ident_list(&mut parties);
                    }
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
                        let expr = self.parse_expr();
                        if !is_dup {
                            realizes = Some(expr);
                        }
                    }
                }
                "requires" | "assuming" => {
                    let target = if kw == "requires" { &mut requires } else { &mut assuming };
                    if self.at_line_end()
                        || self.check(&TokenKind::Colon)
                        || self.check(&TokenKind::LBrace)
                    {
                        self.error_at(
                            clause_span,
                            format!("`{kw}` clause in protocol '{name}' requires at least one entry"),
                            None,
                        );
                    } else {
                        loop {
                            let expr = self.parse_expr();
                            if !is_dup {
                                target.push(expr);
                            }
                            if self.eat(&TokenKind::Comma).is_none() || self.nesting_limit_hit {
                                break;
                            }
                        }
                    }
                }
                "threat" => {
                    self.eat(&TokenKind::Colon);
                    let text = self.consume_threat_text();
                    if text.trim().is_empty() {
                        self.error_at(
                            clause_span,
                            format!("`threat` clause in protocol '{name}' requires a threat model description"),
                            Some("Write e.g. `threat: PPT` or `threat: semi-honest (1-of-2, PPT)`.".to_string()),
                        );
                    } else if !is_dup {
                        threat = Some(text);
                    }
                }
                "oracles" => loop {
                    if let Some(oname) = self.expect_ident("oracle name") {
                        self.expect(TokenKind::Colon, "':'");
                        let expr = self.parse_expr();
                        if !is_dup {
                            oracles.push((oname.node, expr));
                        }
                    } else {
                        break;
                    }
                    if self.eat(&TokenKind::Comma).is_none() || self.nesting_limit_hit {
                        break;
                    }
                },
                "channels" => {
                    let text = self.consume_line_text();
                    if text.trim().is_empty() {
                        self.error_at(
                            clause_span,
                            format!("`channels` clause in protocol '{name}' cannot be empty"),
                            None,
                        );
                    } else {
                        let span = clause_span.merge(self.prev_span());
                        channels.push(Spanned::new(text, span));
                    }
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
        let start_len = parties.len();
        let list_start = self.peek().span;
        let errs_before = self.errors.len();
        let bracketed = self.eat(&TokenKind::LBracket).is_some();
        while !self.is_eof() && !self.nesting_limit_hit {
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
        if parties.len() == start_len && self.errors.len() == errs_before {
            self.error_at(
                list_start.merge(self.prev_span()),
                "`parties` clause requires at least one party name".to_string(),
                Some("List at least one party name (e.g. `parties: A, B`).".to_string()),
            );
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

    fn is_inline_clause_kw(&self, kw: &str) -> bool {
        self.check_kw(kw)
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon
                    | TokenKind::Eq
                    | TokenKind::LParen
                    | TokenKind::Dot
                    | TokenKind::LBracket
                    | TokenKind::Newline
                    | TokenKind::Semicolon
                    | TokenKind::Dedent
                    | TokenKind::RBrace
                    | TokenKind::Eof
            )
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
        if self.try_parse_inline_parties(parties, seen_clauses)
            || self.try_parse_inline_threat(threat, seen_clauses)
        {
            return true;
        }
        let clause_span = self.peek().span;
        if self.is_inline_clause_kw("threat") {
            self.advance();
            let is_dup = !seen_clauses.insert("threat".to_string());
            if is_dup {
                self.error_at(clause_span, "duplicate `threat` clause in protocol".to_string(), Some("Declare `threat` at most once per protocol.".to_string()));
            }
            let text = self.consume_threat_text();
            if !is_dup {
                *threat = Some(text);
            }
            return true;
        }
        if self.is_inline_clause_kw("realizes") {
            self.advance();
            let is_dup = !seen_clauses.insert("realizes".to_string());
            if is_dup {
                self.error_at(clause_span, "duplicate `realizes` clause in protocol".to_string(), Some("Declare `realizes` at most once per protocol.".to_string()));
            }
            let expr = self.parse_expr();
            if !is_dup {
                *realizes = Some(expr);
            }
            return true;
        }
        let is_requires = self.is_inline_clause_kw("requires");
        if is_requires || self.is_inline_clause_kw("assuming") {
            let kw = if is_requires { "requires" } else { "assuming" };
            self.advance();
            let is_dup = !seen_clauses.insert(kw.to_string());
            if is_dup {
                self.error_at(
                    clause_span,
                    format!("duplicate `{kw}` clause in protocol"),
                    Some(format!("Combine comma-separated items in a single `{kw}` clause.")),
                );
            }
            let target = if is_requires { requires } else { assuming };
            loop {
                let expr = self.parse_expr();
                if !is_dup {
                    target.push(expr);
                }
                if self.eat(&TokenKind::Comma).is_none() || self.nesting_limit_hit {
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
            && !matches!(self.peek_at(2).kind, TokenKind::LBrace)
        {
            let clause_span = self.peek().span;
            self.advance(); // 'parties'
            self.advance(); // ':'
            let is_dup = !seen_clauses.insert("parties".to_string());
            if is_dup {
                self.error_at(
                    clause_span,
                    "duplicate `parties` clause in protocol".to_string(),
                    Some("Declare `parties:` at most once per protocol.".to_string()),
                );
                let mut scratch = Vec::new();
                self.parse_party_ident_list(&mut scratch);
            } else {
                self.parse_party_ident_list(parties);
            }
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
            && !matches!(self.peek_at(2).kind, TokenKind::LBrace)
        {
            let clause_span = self.peek().span;
            self.advance(); // 'threat'
            self.advance(); // ':'
            let is_dup = !seen_clauses.insert("threat".to_string());
            if is_dup {
                self.error_at(
                    clause_span,
                    "duplicate `threat` clause in protocol".to_string(),
                    Some("Declare `threat:` at most once per protocol.".to_string()),
                );
            }
            let text = self.consume_threat_text();
            if text.trim().is_empty() {
                self.error_at(
                    clause_span,
                    "`threat:` clause requires a threat model description".to_string(),
                    Some("Write e.g. `threat: PPT` or `threat: semi-honest (1-of-2, PPT)`.".to_string()),
                );
            } else if !is_dup {
                *threat = Some(text);
            }
            return true;
        }
        false
    }
}
