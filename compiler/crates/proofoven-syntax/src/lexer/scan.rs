use super::token::{Token, TokenKind};
use crate::ast::{ParseError, Span};

pub fn tokenize(source: &str) -> Result<Vec<Token>, Vec<ParseError>> {
    let mut lexer = Lexer::new(source);
    lexer.run();
    if lexer.errors.is_empty() {
        Ok(lexer.tokens)
    } else {
        Err(lexer.errors)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DelimiterKind {
    Paren,
    ListBracket,
    PostfixBracket,
    Brace,
}

pub(super) fn is_bidi_control(ch: char) -> bool {
    matches!(
        ch,
        '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
            | '\u{200E}'
            | '\u{200F}'
            | '\u{061C}'
    )
}

pub(super) struct Lexer<'a> {
    pub(super) src: &'a str,
    pub(super) bytes: &'a [u8],
    pub(super) pos: usize,
    pub(super) line: usize,
    pub(super) col: usize,
    at_line_start: bool,
    indent_stack: Vec<usize>,
    pub(super) delim_stack: Vec<DelimiterKind>,
    pub(super) tokens: Vec<Token>,
    pub(super) errors: Vec<ParseError>,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
            at_line_start: true,
            indent_stack: vec![0],
            delim_stack: Vec::new(),
            tokens: Vec::with_capacity(src.len() / 6 + 16),
            errors: Vec::new(),
        }
    }

    fn run(&mut self) {
        while self.pos < self.bytes.len() {
            if self.at_line_start && self.delim_stack.is_empty() {
                if !self.handle_indentation() {
                    continue;
                }
            }

            if self.pos >= self.bytes.len() {
                break;
            }

            let b = self.bytes[self.pos];
            match b {
                b' ' | b'\t' => {
                    self.advance_ascii(b);
                }
                b'\r' => {
                    self.handle_newline(true);
                }
                b'\n' => {
                    self.handle_newline(false);
                }
                b'/' if self.peek_byte(1) == Some(b'/') => {
                    self.skip_line_comment();
                }
                b'/' if self.peek_byte(1) == Some(b'*') => {
                    self.skip_block_comment();
                }
                b'"' => self.lex_string(),
                b'0'..=b'9' => self.lex_number(),
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.lex_ident_ascii(),
                b'(' => {
                    self.emit_single(TokenKind::LParen);
                    self.delim_stack.push(DelimiterKind::Paren);
                }
                b')' => {
                    self.emit_single(TokenKind::RParen);
                    self.pop_matching_delim(|d| d == DelimiterKind::Paren);
                }
                b'[' => {
                    let is_postfix = self.tokens.last().is_some_and(|t| t.kind.ends_expr());
                    self.emit_single(TokenKind::LBracket);
                    self.delim_stack.push(if is_postfix {
                        DelimiterKind::PostfixBracket
                    } else {
                        DelimiterKind::ListBracket
                    });
                }
                b']' => {
                    self.emit_single(TokenKind::RBracket);
                    self.pop_matching_delim(|d| {
                        matches!(d, DelimiterKind::ListBracket | DelimiterKind::PostfixBracket)
                    });
                }
                b'{' => {
                    self.emit_single(TokenKind::LBrace);
                    self.delim_stack.push(DelimiterKind::Brace);
                }
                b'}' => {
                    self.emit_single(TokenKind::RBrace);
                    self.pop_matching_delim(|d| d == DelimiterKind::Brace);
                }
                b'<' => self.lex_lt(),
                b'>' => self.lex_gt(),
                b'-' => self.lex_minus(),
                b'=' => self.lex_eq(),
                b'~' => self.lex_tilde(),
                b'|' => self.lex_pipe(),
                b'&' => self.lex_amp(),
                b'!' => self.lex_bang(),
                b'.' => self.lex_dot(),
                b'^' => self.lex_caret(),
                b'@' => self.lex_at(),
                b'+' => self.lex_plus(),
                b'*' => self.lex_star(),
                b'/' => self.lex_slash(),
                b'%' => self.lex_percent(),
                b':' => self.emit_single(TokenKind::Colon),
                b';' => self.emit_single(TokenKind::Semicolon),
                b',' => self.emit_single(TokenKind::Comma),
                0x80..=0xFF => self.lex_unicode(),
                _ => {
                    let start = self.pos;
                    let line = self.line;
                    let col = self.col;
                    self.advance_ascii(b);
                    self.errors.push(ParseError {
                        code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                        message: format!("unexpected character {:?}", b as char),
                        span: Span::new(start, self.pos, line, col),
                        hint: None,
                    });
                }
            }
        }

        // Flush pending newline + dedents before EOF.
        let eof_span = Span::new(self.pos, self.pos, self.line, self.col);
        if self.needs_newline_before_eof() {
            self.tokens.push(Token::new(TokenKind::Newline, eof_span));
        }
        while self.indent_stack.len() > 1 {
            self.indent_stack.pop();
            self.tokens.push(Token::new(TokenKind::Dedent, eof_span));
        }
        self.tokens.push(Token::new(TokenKind::Eof, eof_span));
    }

    fn needs_newline_before_eof(&self) -> bool {
        matches!(
            self.tokens.last().map(|t| &t.kind),
            Some(k) if !matches!(k, TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent)
        )
    }

    /// Returns `true` if caller should proceed to lex the token on this line,
    /// or `false` if this line was blank/comment-only and we already moved past it.
    fn handle_indentation(&mut self) -> bool {
        let line_start_pos = self.pos;
        let line_num = self.line;
        let mut width: usize = 0;

        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' => {
                    width += 1;
                    self.pos += 1;
                    self.col += 1;
                }
                b'\t' => {
                    let step = 4 - (width % 4);
                    width += step;
                    self.pos += 1;
                    self.col += 1;
                }
                _ => break,
            }
        }

        loop {
            if self.pos >= self.bytes.len() {
                self.at_line_start = false;
                return false;
            }

            match self.bytes[self.pos] {
                b'\r' => {
                    self.handle_newline(true);
                    return false;
                }
                b'\n' => {
                    self.handle_newline(false);
                    return false;
                }
                b'/' if self.peek_byte(1) == Some(b'/') => {
                    self.skip_line_comment();
                    return false;
                }
                b'/' if self.peek_byte(1) == Some(b'*') => {
                    self.skip_block_comment();
                    // Continue scanning the rest of the line so comment-only lines
                    // produce no INDENT/DEDENT while trailing code preserves `width`.
                    while self.pos < self.bytes.len()
                        && matches!(self.bytes[self.pos], b' ' | b'\t')
                    {
                        self.pos += 1;
                        self.col += 1;
                    }
                    continue;
                }
                _ => break,
            }
        }

        self.at_line_start = false;
        let current = *self.indent_stack.last().unwrap_or(&0);
        let span = if self.line == line_num {
            Span::new(line_start_pos, self.pos, line_num, 1)
        } else {
            Span::new(self.pos, self.pos, self.line, self.col)
        };

        if width > current {
            self.indent_stack.push(width);
            self.tokens.push(Token::new(TokenKind::Indent, span));
        } else if width < current {
            while let Some(&top) = self.indent_stack.last() {
                if top > width {
                    self.indent_stack.pop();
                    self.tokens.push(Token::new(TokenKind::Dedent, span));
                } else {
                    break;
                }
            }
            if *self.indent_stack.last().unwrap_or(&0) != width {
                // Recover gracefully by pushing the new level so downstream tokens remain aligned.
                self.errors.push(ParseError {
                    code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                    message: format!("inconsistent indentation (got {width} spaces)"),
                    span,
                    hint: Some("align this line with an enclosing block's indentation".to_string()),
                });
                self.indent_stack.push(width);
            }
        }
        true
    }

    fn handle_newline(&mut self, is_cr: bool) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        self.pos += 1;
        if is_cr && self.bytes.get(self.pos) == Some(&b'\n') {
            self.pos += 1;
        }
        self.line += 1;
        self.col = 1;
        if self.delim_stack.is_empty() {
            if let Some(last) = self.tokens.last() {
                if !matches!(
                    last.kind,
                    TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.tokens
                        .push(Token::new(TokenKind::Newline, Span::new(start, self.pos, line, col)));
                }
            }
            self.at_line_start = true;
        }
    }

    fn skip_line_comment(&mut self) {
        self.pos += 2;
        self.col += 2;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'\n' || b == b'\r' {
                break;
            }
            if b >= 0x80 {
                let ch_start = self.pos;
                let ch_line = self.line;
                let ch_col = self.col;
                let Some(ch) = self.next_char() else {
                    break;
                };
                self.report_bidi_if_present(ch, ch_start, ch_line, ch_col);
            } else {
                self.pos += 1;
                self.col += 1;
            }
        }
    }

    fn skip_block_comment(&mut self) {
        let start = self.pos;
        let start_line = self.line;
        let start_col = self.col;
        self.pos += 2;
        self.col += 2;
        let mut depth: usize = 1;

        while self.pos < self.bytes.len() && depth > 0 {
            let b = self.bytes[self.pos];
            if b == b'/' && self.peek_byte(1) == Some(b'*') {
                depth += 1;
                self.pos += 2;
                self.col += 2;
            } else if b == b'*' && self.peek_byte(1) == Some(b'/') {
                depth -= 1;
                self.pos += 2;
                self.col += 2;
            } else if b == b'\r' {
                self.pos += 1;
                if self.bytes.get(self.pos) == Some(&b'\n') {
                    self.pos += 1;
                }
                self.line += 1;
                self.col = 1;
            } else if b == b'\n' {
                self.pos += 1;
                self.line += 1;
                self.col = 1;
            } else if b >= 0x80 {
                let ch_start = self.pos;
                let ch_line = self.line;
                let ch_col = self.col;
                let Some(ch) = self.next_char() else {
                    break;
                };
                self.report_bidi_if_present(ch, ch_start, ch_line, ch_col);
            } else {
                self.pos += 1;
                self.col += 1;
            }
        }

        if depth > 0 {
            self.errors.push(ParseError {
                code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                message: "unterminated block comment".to_string(),
                span: Span::new(start, self.pos, start_line, start_col),
                hint: Some("close the comment with '*/'".to_string()),
            });
        }
    }

    fn pop_matching_delim(&mut self, matches_delim: impl FnOnce(DelimiterKind) -> bool) {
        if self.delim_stack.last().copied().is_some_and(matches_delim) {
            self.delim_stack.pop();
        }
    }

    fn emit_single(&mut self, kind: TokenKind) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        self.pos += 1;
        self.col += 1;
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos, line, col)));
    }

    pub(super) fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.pos
            .checked_add(offset)
            .and_then(|idx| self.bytes.get(idx))
            .copied()
    }

    pub(super) fn is_ident_continue_at(&self, offset: usize) -> bool {
        let Some(idx) = self.pos.checked_add(offset) else {
            return false;
        };
        let Some(&b) = self.bytes.get(idx) else {
            return false;
        };
        if b < 0x80 {
            b.is_ascii_alphanumeric() || b == b'_'
        } else {
            self.src
                .get(idx..)
                .and_then(|s| s.chars().next())
                .is_some_and(|c| c.is_alphanumeric())
        }
    }

    fn advance_ascii(&mut self, _b: u8) {
        self.pos += 1;
        self.col += 1;
    }

    pub(super) fn advance_n(&mut self, n: usize) {
        self.pos += n;
        self.col += n;
    }

    pub(super) fn next_char(&mut self) -> Option<char> {
        let ch = self.src.get(self.pos..)?.chars().next()?;
        self.pos += ch.len_utf8();
        self.col += 1;
        Some(ch)
    }

    pub(super) fn report_bidi_if_present(
        &mut self,
        ch: char,
        start: usize,
        line: usize,
        col: usize,
    ) -> bool {
        if !is_bidi_control(ch) {
            return false;
        }
        self.errors.push(ParseError {
            code: "E_SYN_INVALID_LITERAL".to_string(),
            message: format!(
                "forbidden Unicode bidirectional control character U+{:04X}",
                ch as u32
            ),
            span: Span::new(start, self.pos, line, col),
            hint: Some(
                "remove the invisible bidirectional formatting character (use '\\u{...}' inside strings if needed)"
                    .to_string(),
            ),
        });
        true
    }
}
