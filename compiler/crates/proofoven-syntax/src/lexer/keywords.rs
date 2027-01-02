use super::scan::Lexer;
use super::token::{Token, TokenKind};
use crate::ast::{ParseError, Span};

impl<'a> Lexer<'a> {
    pub(super) fn lex_ident_ascii(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
                self.col += 1;
            } else {
                break;
            }
        }
        let text = &self.src[start..self.pos];
        if (text == "hex" || text == "HEX") && self.bytes.get(self.pos) == Some(&b'"') {
            self.lex_hex_bytes(start, line, col);
            return;
        }
        if text.eq_ignore_ascii_case("hex")
            && text != "hex"
            && text != "HEX"
            && self.bytes.get(self.pos) == Some(&b'"')
        {
            let prefix = text.to_string();
            // Consume through closing '"' (or line end) so no stray string token follows.
            self.pos += 1;
            self.col += 1;
            let content_start = self.pos;
            let mut content_end = self.pos;
            while self.pos < self.bytes.len() {
                match self.bytes[self.pos] {
                    b'"' => {
                        content_end = self.pos;
                        self.pos += 1;
                        self.col += 1;
                        break;
                    }
                    b'\n' | b'\r' => {
                        content_end = self.pos;
                        break;
                    }
                    b'\\' => {
                        self.pos += 1;
                        self.col += 1;
                        if self.pos < self.bytes.len() {
                            let ch_start = self.pos;
                            let ch_line = self.line;
                            let ch_col = self.col;
                            if let Some(ch) = self.next_char() {
                                self.report_bidi_if_present(ch, ch_start, ch_line, ch_col);
                            }
                        }
                        content_end = self.pos;
                    }
                    b if b >= 0x80 => {
                        let ch_start = self.pos;
                        let ch_line = self.line;
                        let ch_col = self.col;
                        if let Some(ch) = self.next_char() {
                            self.report_bidi_if_present(ch, ch_start, ch_line, ch_col);
                        } else {
                            break;
                        }
                        content_end = self.pos;
                    }
                    _ => {
                        self.pos += 1;
                        self.col += 1;
                        content_end = self.pos;
                    }
                }
            }
            let content = self.src.get(content_start..content_end).unwrap_or("");
            let span = Span::new(start, self.pos, line, col);
            self.errors.push(ParseError {
                code: "E_SYN_INVALID_LITERAL".to_string(),
                message: format!(
                    "invalid hex byte literal prefix '{prefix}' before string literal"
                ),
                span,
                hint: Some(format!(
                    "use hex\"{content}\" (or HEX\"{content}\") for a hex byte literal, or Hex(\"{content}\") to call Hex"
                )),
            });
            return;
        }
        if text == "xor"
            && self.bytes.get(self.pos) == Some(&b'=')
            && self.peek_byte(1) != Some(b'=')
        {
            self.pos += 1;
            self.col += 1;
            self.tokens.push(Token::new(
                TokenKind::XorEq,
                Span::new(start, self.pos, line, col),
            ));
            return;
        }
        let kind = keyword_or_ident(text);
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos, line, col)));
    }

    pub(super) fn lex_unicode(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        let Some(ch) = self.next_char() else {
            return;
        };
        if self.report_bidi_if_present(ch, start, line, col) {
            return;
        }
        let kind = match ch {
            '←' => {
                if self.bytes.get(self.pos) == Some(&b'$') {
                    self.pos += 1;
                    self.col += 1;
                    TokenKind::SampleArrow
                } else {
                    TokenKind::LeftArrow
                }
            }
            '→' => TokenKind::Arrow,
            '⇒' => TokenKind::Implies,
            '⇔' => TokenKind::Iff,
            '≈' => {
                if self.peek_byte(0) == Some(b'_')
                    && self.peek_byte(1) == Some(b'c')
                    && !self.is_ident_continue_at(2)
                {
                    self.advance_n(2);
                    TokenKind::IndistComp
                } else if self.peek_byte(0) == Some(b'_')
                    && self.peek_byte(1) == Some(b's')
                    && !self.is_ident_continue_at(2)
                {
                    self.advance_n(2);
                    TokenKind::IndistStat
                } else {
                    TokenKind::Indist
                }
            }
            '≡' => TokenKind::IndistPerf,
            '⊕' => {
                if self.bytes.get(self.pos) == Some(&b'=')
                    && self.peek_byte(1) != Some(b'=')
                {
                    self.pos += 1;
                    self.col += 1;
                    TokenKind::XorEq
                } else {
                    TokenKind::Xor
                }
            }
            '⋘' => TokenKind::RotL,
            '⋙' => TokenKind::RotR,
            '‖' => TokenKind::PipePipe,
            '∧' => TokenKind::AmpAmp,
            '∨' => TokenKind::Or,
            '¬' => TokenKind::Not,
            '≠' => TokenKind::NotEq,
            '≤' => TokenKind::Le,
            '≥' => TokenKind::Ge,
            '∈' => TokenKind::In,
            '∀' => TokenKind::Forall,
            '∃' => TokenKind::Exists,
            '∘' => TokenKind::SeqComp,
            '⊗' => TokenKind::Ident("tensor".to_string()),
            '∩' => TokenKind::Ident("inter".to_string()),
            '∪' => TokenKind::Ident("union".to_string()),
            _ if ch.is_alphabetic() => {
                while let Some(next) = self.src.get(self.pos..).and_then(|s| s.chars().next()) {
                    if next.is_alphanumeric() || next == '_' {
                        self.pos += next.len_utf8();
                        self.col += 1;
                    } else {
                        break;
                    }
                }
                keyword_or_ident(self.src.get(start..self.pos).unwrap_or(""))
            }
            _ => {
                self.errors.push(ParseError {
                    code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                    message: format!("unexpected character '{ch}'"),
                    span: Span::new(start, self.pos, line, col),
                    hint: None,
                });
                return;
            }
        };
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos, line, col)));
    }
}

/// Exactly the 26 hard reserved keywords from `crate::keywords::HARD_KEYWORDS`.
/// All contextual keywords remain `TokenKind::Ident`.
pub fn keyword_or_ident(text: &str) -> TokenKind {
    crate::keywords::hard_keyword_token(text)
        .unwrap_or_else(|| TokenKind::Ident(text.to_string()))
}
