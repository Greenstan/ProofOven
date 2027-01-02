use super::scan::Lexer;
use super::token::{Token, TokenKind};
use crate::ast::{ParseError, Span};

impl<'a> Lexer<'a> {
    pub(super) fn lex_string(&mut self) {
        let start = self.pos;
        let start_line = self.line;
        let start_col = self.col;
        self.pos += 1; // opening '"'
        self.col += 1;
        let mut value = String::new();
        let mut closed = false;
        let mut raw_newline_reported = false;

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    self.col += 1;
                    closed = true;
                    break;
                }
                b'\\' => {
                    let esc_start = self.pos;
                    let esc_line = self.line;
                    let esc_col = self.col;
                    self.pos += 1;
                    self.col += 1;
                    if self.pos >= self.bytes.len() {
                        break;
                    }
                    let esc_char_start = self.pos;
                    let esc_char_line = self.line;
                    let esc_char_col = self.col;
                    let Some(esc) = self.next_char() else {
                        break;
                    };
                    if self.report_bidi_if_present(esc, esc_char_start, esc_char_line, esc_char_col)
                    {
                        continue;
                    }
                    match esc {
                        'n' => value.push('\n'),
                        'r' => value.push('\r'),
                        't' => value.push('\t'),
                        '\\' => value.push('\\'),
                        '"' => value.push('"'),
                        '\'' => value.push('\''),
                        '0' => value.push('\0'),
                        'x' => {
                            if let Some(ch) = self.lex_hex_escape(2) {
                                value.push(ch);
                            } else {
                                self.errors.push(ParseError {
                                    code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                                    message: "invalid '\\x' escape sequence".to_string(),
                                    span: Span::new(esc_start, self.pos, esc_line, esc_col),
                                    hint: Some("expected two hex digits after '\\x'".to_string()),
                                });
                            }
                        }
                        'u' => {
                            if self.bytes.get(self.pos) == Some(&b'{') {
                                self.pos += 1;
                                self.col += 1;
                                let hex_start = self.pos;
                                while self.pos < self.bytes.len()
                                    && self.bytes[self.pos] != b'}'
                                    && self.bytes[self.pos].is_ascii_hexdigit()
                                {
                                    self.pos += 1;
                                    self.col += 1;
                                }
                                let hex = self.src.get(hex_start..self.pos).unwrap_or("");
                                if self.bytes.get(self.pos) == Some(&b'}') {
                                    self.pos += 1;
                                    self.col += 1;
                                    if let Some(ch) = u32::from_str_radix(hex, 16)
                                        .ok()
                                        .and_then(char::from_u32)
                                    {
                                        value.push(ch);
                                    } else {
                                        self.errors.push(ParseError {
                                            code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                                            message: format!("invalid unicode scalar '\\u{{{hex}}}'"),
                                            span: Span::new(esc_start, self.pos, esc_line, esc_col),
                                            hint: None,
                                        });
                                    }
                                } else {
                                    self.errors.push(ParseError {
                                        code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                                        message: "unterminated '\\u{...}' escape sequence"
                                            .to_string(),
                                        span: Span::new(esc_start, self.pos, esc_line, esc_col),
                                        hint: None,
                                    });
                                }
                            } else {
                                self.errors.push(ParseError {
                                    code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                                    message: "invalid '\\u' escape sequence".to_string(),
                                    span: Span::new(esc_start, self.pos, esc_line, esc_col),
                                    hint: Some("use '\\u{...}' syntax".to_string()),
                                });
                            }
                        }
                        other => {
                            self.errors.push(ParseError {
                                code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                                message: format!("unknown escape sequence '\\{other}'"),
                                span: Span::new(esc_start, self.pos, esc_line, esc_col),
                                hint: None,
                            });
                        }
                    }
                }
                b'\r' | b'\n' => {
                    if !raw_newline_reported {
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: "raw newline is not allowed in string literals".to_string(),
                            span: Span::new(start, self.pos, start_line, start_col),
                            hint: Some("use the escape sequence '\\n' instead".to_string()),
                        });
                        raw_newline_reported = true;
                    }
                    if b == b'\r' {
                        self.pos += 1;
                        if self.bytes.get(self.pos) == Some(&b'\n') {
                            self.pos += 1;
                        }
                    } else {
                        self.pos += 1;
                    }
                    self.line += 1;
                    self.col = 1;
                }
                _ if b >= 0x80 => {
                    let ch_start = self.pos;
                    let ch_line = self.line;
                    let ch_col = self.col;
                    let Some(ch) = self.next_char() else {
                        break;
                    };
                    if !self.report_bidi_if_present(ch, ch_start, ch_line, ch_col) {
                        value.push(ch);
                    }
                }
                _ => {
                    value.push(b as char);
                    self.pos += 1;
                    self.col += 1;
                }
            }
        }

        if !closed {
            self.errors.push(ParseError {
                code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                message: "unterminated string literal".to_string(),
                span: Span::new(start, self.pos, start_line, start_col),
                hint: Some("add a closing '\"'".to_string()),
            });
        }

        self.tokens.push(Token::new(
            TokenKind::Str(value),
            Span::new(start, self.pos, start_line, start_col),
        ));
    }

    fn lex_hex_escape(&mut self, count: usize) -> Option<char> {
        let end = self.pos.checked_add(count)?;
        let raw_bytes = self.bytes.get(self.pos..end)?;
        if !raw_bytes.iter().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let slice = std::str::from_utf8(raw_bytes).ok()?;
        let val = u32::from_str_radix(slice, 16).ok()?;
        self.pos = end;
        self.col += count;
        char::from_u32(val)
    }

    pub(super) fn lex_hex_bytes(&mut self, start: usize, start_line: usize, start_col: usize) {
        // Consume opening '"'.
        self.pos += 1;
        self.col += 1;
        let mut hex_digits: Vec<u8> = Vec::new();
        let mut closed = false;
        let mut had_invalid = false;

        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    self.col += 1;
                    closed = true;
                    break;
                }
                b' ' | b'\t' | b'_' => {
                    self.pos += 1;
                    self.col += 1;
                }
                b'\r' => {
                    self.pos += 1;
                    if self.bytes.get(self.pos) == Some(&b'\n') {
                        self.pos += 1;
                    }
                    self.line += 1;
                    self.col = 1;
                }
                b'\n' => {
                    self.pos += 1;
                    self.line += 1;
                    self.col = 1;
                }
                b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F' => {
                    hex_digits.push(b);
                    self.pos += 1;
                    self.col += 1;
                }
                _ => {
                    let bad_start = self.pos;
                    let bad_line = self.line;
                    let bad_col = self.col;
                    let Some(ch) = self.next_char() else {
                        break;
                    };
                    had_invalid = true;
                    if !self.report_bidi_if_present(ch, bad_start, bad_line, bad_col) {
                        self.errors.push(ParseError {
                            code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                            message: format!("invalid character '{ch}' in hex byte literal"),
                            span: Span::new(bad_start, self.pos, bad_line, bad_col),
                            hint: Some(
                                "hex byte literals may only contain [0-9a-fA-F], whitespace, or '_'"
                                    .to_string(),
                            ),
                        });
                    }
                }
            }
        }

        let span = Span::new(start, self.pos, start_line, start_col);
        if !closed {
            self.errors.push(ParseError {
                code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                message: "unterminated hex byte literal".to_string(),
                span,
                hint: Some("add a closing '\"'".to_string()),
            });
        } else if !had_invalid && hex_digits.len() % 2 != 0 {
            self.errors.push(ParseError {
                code: "E_SYN_UNEXPECTED_TOKEN".to_string(),
                message: format!(
                    "hex byte literal has odd number of hex digits ({})",
                    hex_digits.len()
                ),
                span,
                hint: Some("each byte requires two hex digits (e.g. hex\"0f\")".to_string()),
            });
        }

        let mut bytes = Vec::with_capacity(hex_digits.len() / 2);
        for pair in hex_digits.chunks_exact(2) {
            bytes.push((hex_nibble(pair[0]) << 4) | hex_nibble(pair[1]));
        }
        self.tokens
            .push(Token::new(TokenKind::HexBytes(bytes), span));
    }
}

pub(super) fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => 0,
    }
}
