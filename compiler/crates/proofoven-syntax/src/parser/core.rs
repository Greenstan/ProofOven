use crate::ast::*;
use crate::lexer::{Token, TokenKind};
use super::{MAX_PARSE_DEPTH, Parser};

impl<'a> Parser<'a> {
    pub(super) fn new(tokens: Vec<Token>, src: &'a str) -> Self {
        Self {
            tokens,
            pos: 0,
            src,
            errors: Vec::new(),
            stop_before_pipe_loss: false,
            stop_before_by: false,
            stop_before_comp_close: None,
            in_braced_block: false,
            in_proto_block: false,
            depth: 0,
            nesting_limit_hit: false,
            pending_cohorts: Vec::new(),
        }
    }

    pub(super) fn enter_nesting(&mut self, span: Span, what: &str) -> bool {
        if self.nesting_limit_hit {
            return false;
        }
        if self.depth >= MAX_PARSE_DEPTH {
            self.nesting_limit_hit = true;
            self.error_code_at(
                "E_SYN_NESTING_LIMIT",
                span,
                format!("maximum nesting depth ({MAX_PARSE_DEPTH}) exceeded while parsing {what}"),
                Some(
                    "Simplify or flatten deeply nested expressions, types, patterns, or blocks."
                        .to_string(),
                ),
            );
            return false;
        }
        self.depth += 1;
        true
    }

    pub(super) fn leave_nesting(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    // ------------------------------------------------------------------
    // Token helpers
    // ------------------------------------------------------------------

    pub(super) fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    pub(super) fn peek_at(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    pub(super) fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            Span::default()
        }
    }

    pub(super) fn prev_kind(&self) -> Option<&TokenKind> {
        if self.pos > 0 {
            Some(&self.tokens[self.pos - 1].kind)
        } else {
            None
        }
    }

    /// Enforce SYN-01: after parsing a statement or top-level declaration in a block/file,
    /// require an explicit terminator (`Newline`, `Semicolon`, `Dedent`, `RBrace`, or `Eof`),
    /// unless the preceding construct already consumed its own terminating `Dedent`/`Newline`/
    /// `Semicolon` or ended on an earlier source line (for newline-separated braced blocks).
    pub(super) fn require_stmt_terminator(&mut self, errs_before: usize) {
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
            self.error_at(
                tok.span,
                format!(
                    "expected newline or ';' after statement, found {}",
                    tok.kind.describe()
                ),
                None,
            );
        }
        self.sync_to_next_stmt();
    }

    /// Enforce SYN-01 after a statement inside a single-line `:` block (such as `if c: return 1`
    /// or `L: a <-$ Z_q; A = g^a`). Returns `true` if a `;` separator was consumed and another
    /// inline statement may follow; returns `false` when the inline block ends.
    pub(super) fn finish_inline_stmt(&mut self, errs_before: usize, allow_else: bool) -> bool {
        if self.eat(&TokenKind::Semicolon).is_some() {
            return true;
        }
        if self.at_line_end() || (allow_else && self.check(&TokenKind::Else)) {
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
            self.error_at(
                tok.span,
                format!(
                    "expected newline or ';' after statement, found {}",
                    tok.kind.describe()
                ),
                None,
            );
        }
        while !matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
        ) {
            self.advance();
        }
        false
    }

    pub(super) fn is_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    pub(super) fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    pub(super) fn check(&self, kind: &TokenKind) -> bool {
        std::mem::discriminant(&self.peek().kind) == std::mem::discriminant(kind)
    }

    pub(super) fn check_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == kw)
    }

    pub(super) fn check_kw_at(&self, offset: usize, kw: &str) -> bool {
        matches!(&self.peek_at(offset).kind, TokenKind::Ident(s) if s == kw)
    }

    pub(super) fn eat(&mut self, kind: &TokenKind) -> Option<Token> {
        if self.check(kind) {
            Some(self.advance())
        } else {
            None
        }
    }

    pub(super) fn eat_kw(&mut self, kw: &str) -> Option<Token> {
        if self.check_kw(kw) {
            Some(self.advance())
        } else {
            None
        }
    }

    pub(super) fn expect(&mut self, kind: TokenKind, expected_desc: &str) -> Option<Token> {
        if self.check(&kind) {
            Some(self.advance())
        } else {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!("expected {expected_desc}, found {}", tok.kind.describe()),
                None,
            );
            None
        }
    }

    pub(super) fn expect_ident(&mut self, what: &str) -> Option<Spanned<String>> {
        match self.peek().kind.clone() {
            TokenKind::Ident(name) => {
                let tok = self.advance();
                Some(Spanned::new(name, tok.span))
            }
            _ => {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    format!("expected {what}, found {}", tok.kind.describe()),
                    None,
                );
                None
            }
        }
    }

    /// Accepts an identifier or a keyword when used in member/field position (`a.field`).
    pub(super) fn eat_field_name(&mut self) -> Option<Spanned<String>> {
        let tok = self.peek().clone();
        let name = match &tok.kind {
            TokenKind::Ident(s) => s.clone(),
            TokenKind::Int { raw, .. } => raw.clone(),
            TokenKind::Import => "import".to_string(),
            TokenKind::Module => "module".to_string(),
            TokenKind::Fn => "fn".to_string(),
            TokenKind::If => "if".to_string(),
            TokenKind::Then => "then".to_string(),
            TokenKind::Else => "else".to_string(),
            TokenKind::Match => "match".to_string(),
            TokenKind::For => "for".to_string(),
            TokenKind::While => "while".to_string(),
            TokenKind::Loop => "loop".to_string(),
            TokenKind::Break => "break".to_string(),
            TokenKind::Continue => "continue".to_string(),
            TokenKind::In => "in".to_string(),
            TokenKind::Return => "return".to_string(),
            TokenKind::Verify => "verify".to_string(),
            TokenKind::Abort => "abort".to_string(),
            TokenKind::Send => "send".to_string(),
            TokenKind::Recv => "recv".to_string(),
            TokenKind::And => "and".to_string(),
            TokenKind::Or => "or".to_string(),
            TokenKind::Not => "not".to_string(),
            TokenKind::Xor => "xor".to_string(),
            TokenKind::True => "true".to_string(),
            TokenKind::False => "false".to_string(),
            TokenKind::Forall => "forall".to_string(),
            TokenKind::Exists => "exists".to_string(),
            _ => return None,
        };
        self.advance();
        Some(Spanned::new(name, tok.span))
    }

    pub(super) fn skip_newlines(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semicolon) {
            self.advance();
        }
    }

    pub(super) fn skip_layout(&mut self) {
        while matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semicolon | TokenKind::Indent | TokenKind::Dedent
        ) {
            self.advance();
        }
    }

    pub(super) fn eat_stmt_end(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semicolon) {
            self.advance();
        }
    }

    pub(super) fn at_line_end(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::Eof | TokenKind::RBrace
        )
    }

    pub(super) fn error_at(&mut self, span: Span, message: String, hint: Option<String>) {
        self.error_code_at("E_SYN_UNEXPECTED_TOKEN", span, message, hint);
    }

    pub(super) fn error_code_at(
        &mut self,
        code: &str,
        span: Span,
        message: String,
        hint: Option<String>,
    ) {
        if self.nesting_limit_hit && code != "E_SYN_NESTING_LIMIT" {
            return;
        }
        self.errors.push(ParseError {
            code: code.to_string(),
            message,
            span,
            hint,
        });
    }

    pub(super) fn sync_to_next_stmt(&mut self) {
        while !self.is_eof() {
            match self.peek().kind {
                TokenKind::Newline | TokenKind::Semicolon => {
                    self.advance();
                    break;
                }
                TokenKind::Dedent => break,
                TokenKind::RBrace => {
                    if !self.in_braced_block {
                        self.advance();
                    }
                    break;
                }
                _ => {
                    self.advance();
                }
            }
        }
    }

    pub(super) fn slice_tokens_text(&self, start_byte: usize, end_byte: usize) -> String {
        let s = start_byte.min(self.src.len());
        let e = end_byte.max(s).min(self.src.len());
        self.src[s..e].trim().to_string()
    }

    pub(super) fn is_pipe_loss_at(&self, offset: usize) -> bool {
        matches!(self.peek_at(offset).kind, TokenKind::Pipe)
            && self.check_kw_at(offset + 1, "loss")
            && matches!(self.peek_at(offset + 2).kind, TokenKind::Colon)
    }

    pub(super) fn consume_line_text(&mut self) -> String {
        let start_byte = self.peek().span.start;
        let mut end_byte = start_byte;
        while !self.at_line_end() {
            let tok = self.advance();
            end_byte = tok.span.end;
        }
        self.slice_tokens_text(start_byte, end_byte)
    }

    /// Consumes a threat specification line (e.g., `Mobile(threshold: t)` or
    /// `malicious static (1-of-2, PPT) in ROM(H)`), stopping before a top-level `{`
    /// or a trailing block-introducing `:` at line end.
    pub(super) fn consume_threat_text(&mut self) -> String {
        let start_byte = self.peek().span.start;
        let mut end_byte = start_byte;
        let mut paren_depth: usize = 0;
        while !self.at_line_end() {
            if paren_depth == 0 {
                if self.check(&TokenKind::LBrace) {
                    break;
                }
                if self.check(&TokenKind::Colon)
                    && matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline | TokenKind::Eof | TokenKind::Dedent
                    )
                {
                    break;
                }
            }
            match self.peek().kind {
                TokenKind::LParen | TokenKind::LBracket => paren_depth += 1,
                TokenKind::RParen | TokenKind::RBracket => {
                    paren_depth = paren_depth.saturating_sub(1);
                }
                _ => {}
            }
            let tok = self.advance();
            end_byte = tok.span.end;
        }
        self.slice_tokens_text(start_byte, end_byte)
    }
}

pub(super) fn parse_int_u64(raw: &str, radix: u32) -> Option<u64> {
    let digits = raw
        .strip_prefix("0x")
        .or_else(|| raw.strip_prefix("0X"))
        .or_else(|| raw.strip_prefix("0b"))
        .or_else(|| raw.strip_prefix("0B"))
        .or_else(|| raw.strip_prefix("0o"))
        .or_else(|| raw.strip_prefix("0O"))
        .unwrap_or(raw);
    u64::from_str_radix(digits, radix).ok()
}
