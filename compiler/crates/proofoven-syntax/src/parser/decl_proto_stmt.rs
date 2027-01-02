use crate::ast::*;
use crate::lexer::TokenKind;
use super::Parser;
use super::core::parse_int_u64;

impl<'a> Parser<'a> {
    fn parse_proto_block(&mut self) -> Vec<Spanned<ProtoStmt>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(ps) = self.parse_proto_stmt() {
                    items.push(ps);
                    self.require_stmt_terminator(errs_before);
                } else {
                    while self.eat(&TokenKind::Semicolon).is_some() {}
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) {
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
        items
    }

    pub(super) fn parse_proto_stmt(&mut self) -> Option<Spanned<ProtoStmt>> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "protocol statement") {
            return None;
        }
        let res = self.parse_proto_stmt_inner();
        self.leave_nesting();
        res
    }

    fn parse_proto_stmt_inner(&mut self) -> Option<Spanned<ProtoStmt>> {
        let start = self.peek().span;
        if self.check_kw("state") && matches!(self.peek_at(1).kind, TokenKind::Colon) {
            self.advance();
            self.advance();
            let inits = self.parse_non_empty_state_block(start);
            return Some(Spanned::new(
                ProtoStmt::State(inits),
                start.merge(self.prev_span()),
            ));
        }
        if self.check_kw("round") {
            if let TokenKind::Int { raw, radix } = self.peek_at(1).kind.clone() {
                self.advance(); // 'round'
                let num_tok = self.advance(); // int
                let round_num = match parse_int_u64(&raw, radix) {
                    Some(n) => n,
                    None => {
                        self.error_at(
                            num_tok.span,
                            format!("round number `{raw}` is out of range (expected u64 integer)"),
                            Some("Use a non-negative integer round number that fits in u64.".to_string()),
                        );
                        0
                    }
                };
                let errs_before = self.errors.len();
                let body = self.parse_proto_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        format!("protocol `round {round_num}` body cannot be empty"),
                        Some(format!("Add at least one party block or message inside `round {round_num}:`.")),
                    );
                }
                return Some(Spanned::new(
                    ProtoStmt::ManualRound { round_num, body },
                    start.merge(self.prev_span()),
                ));
            }
            if self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::In) {
                self.advance(); // 'round'
                let var = self.expect_ident("round variable")?.node;
                self.expect(TokenKind::In, "'in'");
                let range = self.parse_expr();
                let errs_before = self.errors.len();
                let body = self.parse_proto_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        format!("protocol `round {var}` body cannot be empty"),
                        Some(format!("Add at least one party block or message inside `round {var} in ...:`.")),
                    );
                }
                return Some(Spanned::new(
                    ProtoStmt::LoopRound { var, range, body },
                    start.merge(self.prev_span()),
                ));
            }
            if matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::LBrace
            ) {
                let kw_tok = self.advance();
                self.error_at(
                    kw_tok.span,
                    "protocol `round` requires a round number or `<var> in <range>`".to_string(),
                    Some("Write `round 1:` or `round r in 1..=n:`.".to_string()),
                );
                let _ = self.parse_proto_block();
                return None;
            }
            if self.is_ident_at(1)
                || matches!(
                    self.peek_at(1).kind,
                    TokenKind::Float { .. }
                        | TokenKind::Str(_)
                        | TokenKind::HexBytes(_)
                        | TokenKind::True
                        | TokenKind::False
                        | TokenKind::Minus
                        | TokenKind::LParen
                )
            {
                self.advance(); // 'round'
                let bad_tok = self.peek().clone();
                self.error_at(
                    bad_tok.span,
                    format!(
                        "expected integer round number or `<var> in <range>` after `round`, found {}",
                        bad_tok.kind.describe()
                    ),
                    Some("Write `round 1:` or `round r in 1..=n:`.".to_string()),
                );
                while !self.is_eof()
                    && !matches!(
                        self.peek().kind,
                        TokenKind::Colon
                            | TokenKind::LBrace
                            | TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                    )
                {
                    self.advance();
                }
                if matches!(self.peek().kind, TokenKind::Colon | TokenKind::LBrace) {
                    let _ = self.parse_proto_block();
                }
                return None;
            }
        }
        if self.check_kw("phase") {
            if matches!(self.peek_at(1).kind, TokenKind::Str(_)) {
                self.advance(); // 'phase'
                let name_tok = self.advance();
                let name = match name_tok.kind {
                    TokenKind::Str(s) => s,
                    _ => unreachable!(),
                };
                if name.trim().is_empty() {
                    self.error_at(
                        name_tok.span,
                        "protocol `phase` name cannot be empty".to_string(),
                        Some("Provide a non-empty phase name (e.g. `phase \"init\":` or `phase init:`).".to_string()),
                    );
                }
                let errs_before = self.errors.len();
                let body = self.parse_proto_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        format!("protocol `phase {name}` body cannot be empty"),
                        Some(format!("Add at least one round, party block, or message inside `phase {name}:`.")),
                    );
                }
                return Some(Spanned::new(
                    ProtoStmt::Phase { name, body },
                    start.merge(self.prev_span()),
                ));
            }
            if self.is_ident_at(1)
                && matches!(self.peek_at(2).kind, TokenKind::Colon | TokenKind::LBrace)
            {
                self.advance(); // 'phase'
                let name = match self.advance().kind {
                    TokenKind::Ident(s) => s,
                    _ => unreachable!(),
                };
                let errs_before = self.errors.len();
                let body = self.parse_proto_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        format!("protocol `phase {name}` body cannot be empty"),
                        Some(format!("Add at least one round, party block, or message inside `phase {name}:`.")),
                    );
                }
                return Some(Spanned::new(
                    ProtoStmt::Phase { name, body },
                    start.merge(self.prev_span()),
                ));
            }
            if matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace) {
                let kw_tok = self.advance();
                self.error_at(
                    kw_tok.span,
                    "protocol `phase` requires a name before ':'".to_string(),
                    Some("Write `phase <name>:` or `phase \"<name>\":`.".to_string()),
                );
                let _ = self.parse_proto_block();
                return None;
            }
            if self.is_ident_at(1) {
                self.advance(); // 'phase'
                let bad_name = self.advance();
                let found = self.peek().clone();
                self.error_at(
                    found.span,
                    format!(
                        "expected ':' or '{{' after protocol `phase` name '{}', found {}",
                        self.slice_tokens_text(bad_name.span.start, bad_name.span.end),
                        found.kind.describe()
                    ),
                    Some("Write `phase <name>:` followed by rounds or party blocks.".to_string()),
                );
                while !self.is_eof()
                    && !matches!(
                        self.peek().kind,
                        TokenKind::Colon
                            | TokenKind::LBrace
                            | TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                    )
                {
                    self.advance();
                }
                if matches!(self.peek().kind, TokenKind::Colon | TokenKind::LBrace) {
                    let _ = self.parse_proto_block();
                }
                return None;
            }
            if matches!(
                self.peek_at(1).kind,
                TokenKind::Int { .. }
                    | TokenKind::Float { .. }
                    | TokenKind::HexBytes(_)
                    | TokenKind::True
                    | TokenKind::False
            ) {
                self.advance(); // 'phase'
                let bad_tok = self.peek().clone();
                self.error_at(
                    bad_tok.span,
                    format!(
                        "expected phase name (identifier or string literal), found {}",
                        bad_tok.kind.describe()
                    ),
                    Some("Write `phase <name>:` or `phase \"<name>\":`.".to_string()),
                );
                self.sync_to_next_stmt();
                return None;
            }
        }
        if self.check_kw("realizes")
            && matches!(
                self.peek_at(1).kind,
                TokenKind::Newline
                    | TokenKind::Semicolon
                    | TokenKind::Dedent
                    | TokenKind::RBrace
                    | TokenKind::Eof
            )
        {
            let kw_tok = self.advance();
            self.error_at(
                kw_tok.span,
                "`realizes` requires a functionality name and belongs in the protocol header".to_string(),
                Some("Write `protocol P realizes <Functionality>:` in the protocol header.".to_string()),
            );
            return None;
        }
        if self.check_kw("party")
            && matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace)
        {
            let kw_tok = self.advance();
            self.error_at(
                kw_tok.span,
                "protocol `party` block requires a party name before ':'".to_string(),
                Some("Write `party <Name>:` or `<Name>:` for a party block.".to_string()),
            );
            let _ = self.parse_stmt_block();
            return None;
        }
        if self.check_kw("party") && self.is_ident_at(1) {
            self.advance();
            let party = self.expect_ident("party name")?.node;
            if self.check(&TokenKind::LParen) {
                let param_span = self.peek().span;
                self.error_at(
                    param_span,
                    format!("parameters on `party {party}(...)` are not supported"),
                    Some("Remove the parameter list from the party block header.".to_string()),
                );
                let _ = self.parse_param_list();
            }
            let errs_before = self.errors.len();
            let body = self.parse_stmt_block();
            if body.is_empty() && self.errors.len() == errs_before {
                self.error_at(
                    start.merge(self.prev_span()),
                    format!("party block `{party}` body cannot be empty"),
                    Some(format!("Add at least one statement inside `party {party}:`.")),
                );
            }
            return Some(Spanned::new(
                ProtoStmt::PartyBlock { party, body },
                start.merge(self.prev_span()),
            ));
        }
        if self.check_kw("cohort") {
            if let Some(cohort_decl) = self.try_parse_cohort_decl(start) {
                self.pending_cohorts.push(cohort_decl);
                return None;
            }
        }
        if self.check_kw("on_heal") {
            if let Some((args, guard, body)) = self.try_parse_on_heal_handler() {
                return Some(Spanned::new(
                    ProtoStmt::OnHandler {
                        trigger: "heal".to_string(),
                        args,
                        guard,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }
        }
        if self.check_kw("on") {
            if let Some((trigger, args, guard, body)) = self.try_parse_on_handler() {
                return Some(Spanned::new(
                    ProtoStmt::OnHandler {
                        trigger,
                        args,
                        guard,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }
        }
        // Inline message arrow: `L -> S: (r, C_r, pi_L)`
        if let TokenKind::Ident(from) = self.peek().kind.clone() {
            if matches!(self.peek_at(1).kind, TokenKind::Arrow)
                && matches!(self.peek_at(2).kind, TokenKind::Ident(_))
                && matches!(self.peek_at(3).kind, TokenKind::Colon)
            {
                self.advance(); // from
                self.advance(); // '->'
                let to = self.expect_ident("recipient party")?.node;
                self.advance(); // ':'
                let msg = self.parse_expr();
                return Some(Spanned::new(
                    ProtoStmt::SendArrow { from, to, msg },
                    start.merge(self.prev_span()),
                ));
            }
            // Inline party block: `L: ...`
            if matches!(self.peek_at(1).kind, TokenKind::Colon) {
                self.advance(); // party
                let errs_before = self.errors.len();
                let body = self.parse_party_block_after_colon();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        format!("party block `{from}` body cannot be empty"),
                        Some(format!("Add at least one statement inside `{from}:`.")),
                    );
                }
                return Some(Spanned::new(
                    ProtoStmt::PartyBlock { party: from, body },
                    start.merge(self.prev_span()),
                ));
            }
        }

        let stmt = self.parse_stmt()?;
        if let Stmt::Expr(Spanned {
            node: Expr::Ident(ref name),
            span,
        }) = stmt.node
        {
            let msg = match name.as_str() {
                "phase" => "protocol `phase` requires a name and block (`phase <name>:`)".to_string(),
                "round" => "protocol `round` requires a round number or `<var> in <range>`".to_string(),
                "party" => "protocol `party` block requires a party name before ':'".to_string(),
                "parties" => "`parties` clause requires `:` and at least one party name".to_string(),
                "threat" | "requires" | "assuming" | "realizes" => {
                    format!("`{name}` clause in protocol is missing its argument")
                }
                other => format!("unexpected bare identifier `{other}` in protocol body"),
            };
            self.error_at(
                span,
                msg,
                Some("Protocol bodies accept `parties:`, `state:`, `phase`, `round`, `party`/`<P>:`, `<A> -> <B>:`, `on` handlers, and statements.".to_string()),
            );
            return None;
        }
        let sp = stmt.span;
        Some(Spanned::new(ProtoStmt::Stmt(stmt.node), sp))
    }
}
