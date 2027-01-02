use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use super::Parser;

impl<'a> Parser<'a> {
    pub(super) fn parse_refine_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'refine'
        let target = self.expect_ident("theorem name")?.node;
        let body = self.parse_refine_block();
        Some(Spanned::new(
            TopDecl::Refine { target, body },
            start.merge(self.prev_span()),
        ))
    }

    pub(super) fn parse_refine_block(&mut self) -> Vec<Spanned<Stmt>> {
        let mut stmts = Vec::new();
        let mut seen_fields: Vec<String> = Vec::new();
        let record = |stmts: &mut Vec<Spanned<Stmt>>,
                      seen_fields: &mut Vec<String>,
                      self_: &mut Self,
                      s: Spanned<Stmt>| {
            if let Stmt::Assign {
                pattern: Pattern::Ident(key),
                ..
            } = &s.node
            {
                if seen_fields.iter().any(|k| k == key) {
                    self_.error_at(
                        s.span,
                        format!("duplicate refine field `{key}`"),
                        Some("Specify each refine field (profile, target, params, estimators) at most once.".to_string()),
                    );
                } else {
                    seen_fields.push(key.clone());
                }
            }
            stmts.push(s);
        };
        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(s) = self.parse_refine_entry() {
                    record(&mut stmts, &mut seen_fields, self, s);
                }
                self.eat(&TokenKind::Semicolon);
                self.skip_newlines();
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
            return stmts;
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return stmts;
        }
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                let before = self.pos;
                if let Some(s) = self.parse_refine_entry() {
                    record(&mut stmts, &mut seen_fields, self, s);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) && !self.nesting_limit_hit {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        }
        stmts
    }

    fn refine_line_tokens(&mut self) -> Vec<Token> {
        let mut out = Vec::new();
        let mut depth = 0i32;
        while !self.is_eof() {
            let kind = self.peek().kind.clone();
            if depth == 0
                && matches!(
                    kind,
                    TokenKind::Newline
                        | TokenKind::Semicolon
                        | TokenKind::Dedent
                        | TokenKind::RBrace
                        | TokenKind::Eof
                )
            {
                break;
            }
            match kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    depth = depth.saturating_sub(1)
                }
                _ => {}
            }
            out.push(self.advance());
        }
        out
    }

    fn refine_tokens_text(&self, toks: &[Token]) -> String {
        match (toks.first(), toks.last()) {
            (Some(a), Some(b)) => self.slice_tokens_text(a.span.start, b.span.end),
            _ => String::new(),
        }
    }

    fn refine_split_groups(toks: &[Token]) -> Vec<Vec<Token>> {
        let mut groups = Vec::new();
        let mut cur = Vec::new();
        let mut depth = 0i32;
        for tok in toks {
            match tok.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    depth = depth.saturating_sub(1)
                }
                TokenKind::Comma | TokenKind::Semicolon if depth == 0 => {
                    if !cur.is_empty() {
                        groups.push(std::mem::take(&mut cur));
                    }
                    continue;
                }
                _ => {}
            }
            cur.push(tok.clone());
        }
        if !cur.is_empty() {
            groups.push(cur);
        }
        groups
    }

    fn refine_kv_entries(
        &mut self,
        tokens: &[Token],
        field: &str,
        allowed_keys: &[&str],
        metric_value: bool,
        canonicalize: Option<fn(&str) -> Option<&'static str>>,
    ) -> Vec<(Spanned<Expr>, Spanned<Expr>)> {
        let mut entries = Vec::new();
        for group in Self::refine_split_groups(tokens) {
            let start_tok = group[0].clone();
            let key = match &start_tok.kind {
                TokenKind::Ident(k) => k.clone(),
                _ => {
                    self.error_at(
                        start_tok.span,
                        format!(
                            "expected key in refine `{field}:` entry, found {}",
                            start_tok.kind.describe()
                        ),
                        Some("Use `key = value` pairs separated by commas.".to_string()),
                    );
                    continue;
                }
            };
            let sep_idx = group
                .iter()
                .position(|t| matches!(t.kind, TokenKind::Eq | TokenKind::Colon));
            let Some(sep_idx) = sep_idx else {
                self.error_at(
                    start_tok.span,
                    format!("expected `=` after refine `{field}` key `{key}`"),
                    None,
                );
                continue;
            };
            let value_toks = if sep_idx + 1 < group.len() {
                &group[sep_idx + 1..]
            } else {
                &[][..]
            };
            if value_toks.is_empty() {
                self.error_at(
                    start_tok.span,
                    format!("missing value for refine `{field}` key `{key}`"),
                    None,
                );
                continue;
            }
            let key_low = key.to_ascii_lowercase();
            if !allowed_keys.iter().any(|k| *k == key_low) {
                self.error_at(
                    start_tok.span,
                    format!(
                        "unknown refine `{field}` key `{key}` (allowed: {})",
                        allowed_keys.join(", ")
                    ),
                    Some(format!(
                        "Use only the documented `{field}:` keys: {}.",
                        allowed_keys.join(", ")
                    )),
                );
                continue;
            }
            let val_span = value_toks[0].span.merge(value_toks[value_toks.len() - 1].span);
            let mut val_text = self.refine_tokens_text(value_toks);
            if metric_value && key_low == "metric" {
                let canonical = match val_text.to_ascii_lowercase().as_str() {
                    "br-fixed" | "br" | "brfixed" => Some("br-fixed"),
                    "mw-workfactor" | "mw" | "mwworkfactor" => Some("mw-workfactor"),
                    _ => None,
                };
                match canonical {
                    Some(c) => val_text = c.to_string(),
                    None => {
                        self.error_at(
                            val_span,
                            format!(
                                "invalid refine metric `{val_text}` (expected `br-fixed` or `mw-workfactor`)"
                            ),
                            Some("Set `metric = br-fixed` or `metric = mw-workfactor`.".to_string()),
                        );
                        continue;
                    }
                }
            }
            if let Some(f) = canonicalize
                && let Some(c) = f(&val_text)
            {
                val_text = c.to_string();
            }
            let key_span = start_tok.span;
            entries.push((
                Spanned::new(Expr::Str(key), key_span),
                Spanned::new(Expr::Str(val_text), val_span),
            ));
        }
        entries
    }

    fn parse_refine_target_tokens(&mut self, tokens: &[Token], field_span: Span) -> Option<Expr> {
        let text = self.refine_tokens_text(tokens);
        let parts: Vec<&str> = text.split_whitespace().collect();
        if parts.is_empty() {
            self.error_at(
                field_span,
                "empty refine `target:` (expected `classical <N> bits` or `quantum <N> bits`)"
                    .to_string(),
                Some("Write e.g. `target: classical 128 bits`.".to_string()),
            );
            return None;
        }
        let mut idx = 0usize;
        let mut quantum = false;
        match parts[0].to_ascii_lowercase().as_str() {
            "classical" => idx = 1,
            "quantum" | "pq" | "qrom" | "post-quantum" | "postquantum" => {
                quantum = true;
                idx = 1;
            }
            _ => {}
        }
        if idx >= parts.len() {
            self.error_at(
                field_span,
                format!(
                    "invalid refine `target:` '{text}' (expected `<N> bits` or `classical|quantum <N> bits`)"
                ),
                Some("Write e.g. `target: classical 128 bits`.".to_string()),
            );
            return None;
        }
        let bits_raw = parts[idx].replace('_', "");
        let bits: i128 = match bits_raw.parse::<i128>() {
            Ok(v) if v > 0 => v,
            _ => {
                self.error_at(
                    field_span,
                    format!(
                        "invalid refine `target:` bit count '{}' (expected a positive integer)",
                        parts[idx]
                    ),
                    Some("Write e.g. `target: classical 128 bits`.".to_string()),
                );
                return None;
            }
        };
        idx += 1;
        if idx >= parts.len() || !parts[idx].eq_ignore_ascii_case("bits") {
            self.error_at(
                field_span,
                format!(
                    "invalid refine `target:` '{text}' (expected the word `bits` after the bit count)"
                ),
                Some("Write e.g. `target: classical 128 bits`.".to_string()),
            );
            return None;
        }
        idx += 1;
        if idx != parts.len() {
            self.error_at(
                field_span,
                format!("unexpected trailing tokens in refine `target:` '{text}'"),
                Some("Write exactly `target: classical <N> bits` or `target: quantum <N> bits`.".to_string()),
            );
            return None;
        }
        let mode_key = Spanned::new(Expr::Str("mode".to_string()), field_span);
        let mode_val = Spanned::new(
            Expr::Str(if quantum { "quantum" } else { "classical" }.to_string()),
            field_span,
        );
        let bits_key = Spanned::new(Expr::Str("bits".to_string()), field_span);
        let bits_val = Spanned::new(Expr::Int(bits), field_span);
        Some(Expr::Map(vec![(mode_key, mode_val), (bits_key, bits_val)]))
    }

    fn parse_refine_estimator_tokens(
        &mut self,
        tokens: &[Token],
        field_span: Span,
    ) -> Vec<(Spanned<Expr>, Spanned<Expr>)> {
        let mut entries = Vec::new();
        for group in Self::refine_split_groups(tokens) {
            let mut depth = 0i32;
            let mut eq_idx = None;
            for (i, tok) in group.iter().enumerate() {
                match tok.kind {
                    TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                    TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                        depth = depth.saturating_sub(1)
                    }
                    TokenKind::Eq if depth == 0 => {
                        eq_idx = Some(i);
                        break;
                    }
                    _ => {}
                }
            }
            let Some(eq_idx) = eq_idx else {
                self.error_at(
                    group[0].span,
                    "expected `assumption = estimator` entry in refine `estimators:`".to_string(),
                    Some("Write e.g. `DDH(G) = PollardRho`.".to_string()),
                );
                continue;
            };
            let lhs_toks = &group[..eq_idx];
            let rhs_toks = if eq_idx + 1 < group.len() {
                &group[eq_idx + 1..]
            } else {
                &[][..]
            };
            if lhs_toks.is_empty() || rhs_toks.is_empty() {
                self.error_at(
                    group[0].span,
                    "empty assumption or estimator in refine `estimators:` entry".to_string(),
                    Some("Write e.g. `DDH(G) = PollardRho`.".to_string()),
                );
                continue;
            }
            let lhs = self.refine_tokens_text(lhs_toks);
            let rhs = self.refine_tokens_text(rhs_toks);
            let lspan = lhs_toks[0].span.merge(lhs_toks[lhs_toks.len() - 1].span);
            let rspan = rhs_toks[0].span.merge(rhs_toks[rhs_toks.len() - 1].span);
            entries.push((
                Spanned::new(Expr::Str(lhs), lspan),
                Spanned::new(Expr::Str(rhs), rspan),
            ));
        }
        let _ = field_span;
        entries
    }

    fn parse_refine_entry(&mut self) -> Option<Spanned<Stmt>> {
        let start = self.peek().span;
        if let TokenKind::Ident(key) = self.peek().kind.clone()
            && matches!(self.peek_at(1).kind, TokenKind::Colon)
        {
            self.advance(); // key
            self.advance(); // ':'
            let field_span = start.merge(self.prev_span());
            let key_low = key.to_ascii_lowercase();
            if !matches!(key_low.as_str(), "profile" | "target" | "params" | "estimators") {
                let _ = self.refine_line_tokens();
                self.error_at(
                    field_span,
                    format!(
                        "unknown refine field `{key}` (expected `profile`, `target`, `params`, or `estimators`)"
                    ),
                    Some("Use only `profile:`, `target:`, `params:`, and `estimators:` inside a `refine` block.".to_string()),
                );
                return None;
            }
            let expr = match key_low.as_str() {
                "target" => {
                    let tokens = self.refine_line_tokens();
                    let e = self.parse_refine_target_tokens(&tokens, field_span)?;
                    Spanned::new(e, field_span.merge(self.prev_span()))
                }
                "profile" | "params" => {
                    let tokens = self.refine_line_tokens();
                    let profile_keys = [
                        "delta", "q_h", "qh", "q", "lambda", "metric", "u", "n", "rounds",
                        "d", "ell", "m_max", "n_max", "q_d", "q_t", "q_v", "v_max", "t",
                        "threshold", "k", "eta", "sigma", "beta", "beta_sis", "m", "kappa",
                        "alpha", "queries", "rounds",
                    ];
                    let param_keys = [
                        "g", "n", "k", "q", "t", "eta", "sigma", "beta", "beta_sis", "modulus",
                        "rsa_bits", "n_bits", "cipher", "threshold", "parties", "signers",
                        "total", "e", "f", "lambda", "delta", "q_h",
                    ];
                    let allowed: &[&str] = if key_low == "profile" {
                        &profile_keys
                    } else {
                        &param_keys
                    };
                    let entries = self.refine_kv_entries(
                        &tokens,
                        &key_low,
                        allowed,
                        key_low == "profile",
                        None,
                    );
                    let span = field_span.merge(self.prev_span());
                    Spanned::new(Expr::Map(entries), span)
                }
                "estimators" => {
                    if matches!(self.peek().kind, TokenKind::Newline) {
                        // Block form: `estimators:\n  DDH(G) = PollardRho`
                        self.advance();
                        let mut all_entries = Vec::new();
                        if self.eat(&TokenKind::Indent).is_some() {
                            while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                                let before = self.pos;
                                let line_tokens = self.refine_line_tokens();
                                all_entries.extend(self.parse_refine_estimator_tokens(
                                    &line_tokens,
                                    field_span,
                                ));
                                self.eat_stmt_end();
                                if self.pos == before && !self.check(&TokenKind::Dedent) {
                                    self.advance();
                                }
                            }
                            self.eat(&TokenKind::Dedent);
                        }
                        let span = field_span.merge(self.prev_span());
                        Spanned::new(Expr::Map(all_entries), span)
                    } else {
                        let tokens = self.refine_line_tokens();
                        let entries = self.parse_refine_estimator_tokens(&tokens, field_span);
                        let span = field_span.merge(self.prev_span());
                        Spanned::new(Expr::Map(entries), span)
                    }
                }
                _ => unreachable!(),
            };
            let span = start.merge(self.prev_span());
            return Some(Spanned::new(
                Stmt::Assign {
                    pattern: Pattern::Ident(key),
                    ty: None,
                    value: expr,
                },
                span,
            ));
        }
        // Reject arbitrary stray entries inside refine blocks.
        let tok = self.advance();
        self.error_at(
            tok.span,
            format!(
                "expected refine field (`profile:`, `target:`, `params:`, or `estimators:`), found {}",
                tok.kind.describe()
            ),
            Some("Refine entries must be structured `key: value` fields.".to_string()),
        );
        while !self.at_line_end() && !matches!(self.peek().kind, TokenKind::RBrace) {
            self.advance();
        }
        let _ = start;
        None
    }
}
