use super::literals::hex_nibble;
use super::scan::{DelimiterKind, Lexer};
use super::token::{Token, TokenKind};
use crate::ast::{ParseError, Span};

impl<'a> Lexer<'a> {
    pub(super) fn lex_number(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;

        if self.bytes[self.pos] == b'0' {
            match self.peek_byte(1) {
                Some(b'x') | Some(b'X') => {
                    self.pos += 2;
                    self.col += 2;
                    let dstart = self.pos;
                    while self.pos < self.bytes.len()
                        && (self.bytes[self.pos].is_ascii_alphanumeric()
                            || self.bytes[self.pos] == b'_')
                    {
                        self.pos += 1;
                        self.col += 1;
                    }
                    let raw_body = &self.src[dstart..self.pos];
                    let span = Span::new(start, self.pos, line, col);
                    if let Some(bad) = raw_body
                        .chars()
                        .find(|c| !c.is_ascii_hexdigit() && *c != '_')
                    {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!(
                                "invalid hexadecimal digit '{bad}' in literal '{full}'"
                            ),
                            span,
                            hint: Some(
                                "hexadecimal literals may only contain digits [0-9a-fA-F] and '_'"
                                    .to_string(),
                            ),
                        });
                        return;
                    }
                    let digits: String = raw_body.chars().filter(|&c| c != '_').collect();
                    if digits.is_empty() {
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: "expected hexadecimal digits after '0x'".to_string(),
                            span,
                            hint: None,
                        });
                        return;
                    }
                    if raw_body.ends_with('_') {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!(
                                "trailing '_' is not allowed in integer literal '{full}'"
                            ),
                            span,
                            hint: Some("remove the trailing underscore".to_string()),
                        });
                        return;
                    }
                    let raw = format!("0x{digits}");
                    self.tokens.push(Token::new(
                        TokenKind::Int {
                            raw: raw.clone(),
                            radix: 16,
                        },
                        span,
                    ));
                    self.check_bit_width_suffix(start, line, col, &raw, &digits, 16);
                    return;
                }
                Some(b'b') | Some(b'B') => {
                    self.pos += 2;
                    self.col += 2;
                    let dstart = self.pos;
                    while self.pos < self.bytes.len()
                        && (self.bytes[self.pos].is_ascii_alphanumeric()
                            || self.bytes[self.pos] == b'_')
                    {
                        self.pos += 1;
                        self.col += 1;
                    }
                    let raw_body = &self.src[dstart..self.pos];
                    let span = Span::new(start, self.pos, line, col);
                    if let Some(bad) = raw_body.chars().find(|c| !matches!(c, '0' | '1' | '_')) {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!("invalid binary digit '{bad}' in literal '{full}'"),
                            span,
                            hint: Some(
                                "binary literals may only contain digits '0', '1', and '_'"
                                    .to_string(),
                            ),
                        });
                        return;
                    }
                    let digits: String = raw_body.chars().filter(|&c| c != '_').collect();
                    if digits.is_empty() {
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: "expected binary digits after '0b'".to_string(),
                            span,
                            hint: None,
                        });
                        return;
                    }
                    if raw_body.ends_with('_') {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!(
                                "trailing '_' is not allowed in integer literal '{full}'"
                            ),
                            span,
                            hint: Some("remove the trailing underscore".to_string()),
                        });
                        return;
                    }
                    let raw = format!("0b{digits}");
                    self.tokens.push(Token::new(
                        TokenKind::Int {
                            raw: raw.clone(),
                            radix: 2,
                        },
                        span,
                    ));
                    self.check_bit_width_suffix(start, line, col, &raw, &digits, 2);
                    return;
                }
                Some(b'o') | Some(b'O') => {
                    self.pos += 2;
                    self.col += 2;
                    let dstart = self.pos;
                    while self.pos < self.bytes.len()
                        && (self.bytes[self.pos].is_ascii_alphanumeric()
                            || self.bytes[self.pos] == b'_')
                    {
                        self.pos += 1;
                        self.col += 1;
                    }
                    let raw_body = &self.src[dstart..self.pos];
                    let span = Span::new(start, self.pos, line, col);
                    if let Some(bad) = raw_body.chars().find(|c| !matches!(c, '0'..='7' | '_')) {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!("invalid octal digit '{bad}' in literal '{full}'"),
                            span,
                            hint: Some(
                                "octal literals may only contain digits [0-7] and '_'".to_string(),
                            ),
                        });
                        return;
                    }
                    let digits: String = raw_body.chars().filter(|&c| c != '_').collect();
                    if digits.is_empty() {
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: "expected octal digits after '0o'".to_string(),
                            span,
                            hint: None,
                        });
                        return;
                    }
                    if raw_body.ends_with('_') {
                        let full = &self.src[start..self.pos];
                        self.errors.push(ParseError {
                            code: "E_SYN_INVALID_LITERAL".to_string(),
                            message: format!(
                                "trailing '_' is not allowed in integer literal '{full}'"
                            ),
                            span,
                            hint: Some("remove the trailing underscore".to_string()),
                        });
                        return;
                    }
                    let raw = format!("0o{digits}");
                    self.tokens.push(Token::new(
                        TokenKind::Int {
                            raw: raw.clone(),
                            radix: 8,
                        },
                        span,
                    ));
                    self.check_bit_width_suffix(start, line, col, &raw, &digits, 8);
                    return;
                }
                _ => {}
            }
        }

        while self.pos < self.bytes.len()
            && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_')
        {
            self.pos += 1;
            self.col += 1;
        }
        let int_end = self.pos;
        let mut has_trailing_underscore = self.src[start..int_end].ends_with('_');

        let prev_is_dot = matches!(
            self.tokens.last().map(|t| &t.kind),
            Some(TokenKind::Dot)
        );
        let mut is_float = false;
        if !prev_is_dot && self.bytes.get(self.pos) == Some(&b'.') {
            let next1 = self.peek_byte(1);
            let is_decimal_digits = next1.is_some_and(|b| b.is_ascii_digit());
            let is_bare_dot_float = next1
                .map(|b| b != b'.' && !b.is_ascii_alphabetic() && b != b'_')
                .unwrap_or(true);
            if is_decimal_digits || is_bare_dot_float {
                is_float = true;
                self.pos += 1;
                self.col += 1;
                let fstart = self.pos;
                while self.pos < self.bytes.len()
                    && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_')
                {
                    self.pos += 1;
                    self.col += 1;
                }
                if self.src[fstart..self.pos].ends_with('_') {
                    has_trailing_underscore = true;
                }
            }
        }

        if matches!(self.bytes.get(self.pos), Some(b'e') | Some(b'E')) {
            let next1 = self.peek_byte(1);
            let next2 = self.peek_byte(2);
            let has_exp = matches!(next1, Some(b'0'..=b'9'))
                || (matches!(next1, Some(b'+') | Some(b'-'))
                    && matches!(next2, Some(b'0'..=b'9')));
            if has_exp {
                is_float = true;
                self.pos += 1;
                self.col += 1;
                if matches!(self.bytes.get(self.pos), Some(b'+') | Some(b'-')) {
                    self.pos += 1;
                    self.col += 1;
                }
                let estart = self.pos;
                while self.pos < self.bytes.len()
                    && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_')
                {
                    self.pos += 1;
                    self.col += 1;
                }
                if self.src[estart..self.pos].ends_with('_') {
                    has_trailing_underscore = true;
                }
            }
        }

        let span = Span::new(start, self.pos, line, col);
        if has_trailing_underscore {
            let full = &self.src[start..self.pos];
            self.errors.push(ParseError {
                code: "E_SYN_INVALID_LITERAL".to_string(),
                message: format!("trailing '_' is not allowed in numeric literal '{full}'"),
                span,
                hint: Some("remove the trailing underscore".to_string()),
            });
            return;
        }

        let cleaned: String = self.src[start..self.pos]
            .chars()
            .filter(|&c| c != '_')
            .collect();
        if is_float {
            match cleaned.parse::<f64>() {
                Ok(value) if value.is_finite() => self
                    .tokens
                    .push(Token::new(TokenKind::Float { raw: cleaned, value }, span)),
                Ok(_) => self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("float literal '{cleaned}' is out of range"),
                    span,
                    hint: Some("use a finite float literal".to_string()),
                }),
                Err(_) => self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("invalid float literal '{cleaned}'"),
                    span,
                    hint: None,
                }),
            }
        } else {
            self.tokens.push(Token::new(
                TokenKind::Int {
                    raw: cleaned.clone(),
                    radix: 10,
                },
                span,
            ));
            self.check_bit_width_suffix(start, line, col, &cleaned, &cleaned, 10);
        }
    }

    fn is_colon_separator_context(
        &self,
        prev_kind: Option<&TokenKind>,
        wend: usize,
        radix: u32,
    ) -> bool {
        let Some(delim) = self.delim_stack.last() else {
            return false;
        };
        let next = self.next_non_ws_byte(wend);
        let is_sep_op = |b: u8| {
            matches!(b, b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'<' | b'>')
        };
        match delim {
            DelimiterKind::PostfixBracket => {
                matches!(prev_kind, Some(TokenKind::LBracket))
                    && next.is_some_and(|b| b == b']' || (radix == 10 && is_sep_op(b)))
            }
            DelimiterKind::Brace => {
                matches!(prev_kind, Some(TokenKind::LBrace | TokenKind::Comma))
                    && next.is_some_and(|b| matches!(b, b',' | b'}') || is_sep_op(b))
            }
            DelimiterKind::Paren | DelimiterKind::ListBracket => false,
        }
    }

    fn next_non_ws_byte(&self, mut idx: usize) -> Option<u8> {
        while let Some(&b) = self.bytes.get(idx) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                idx += 1;
            } else {
                return Some(b);
            }
        }
        None
    }

    fn check_bit_width_suffix(
        &mut self,
        lit_start: usize,
        lit_line: usize,
        lit_col: usize,
        display_raw: &str,
        digits: &str,
        radix: u32,
    ) {
        if self.bytes.get(self.pos) != Some(&b':') {
            return;
        }
        let Some(wstart) = self.pos.checked_add(1) else {
            return;
        };
        let Some(&first) = self.bytes.get(wstart) else {
            return;
        };
        if !first.is_ascii_digit() {
            return;
        }
        // Do not misinterpret map entries like `0x03:0x04` or `1:0b10` as width suffixes.
        if first == b'0'
            && matches!(
                wstart.checked_add(1).and_then(|i| self.bytes.get(i)),
                Some(b'x' | b'X' | b'b' | b'B' | b'o' | b'O')
            )
        {
            return;
        }
        let mut wend = wstart;
        while wend < self.bytes.len()
            && (self.bytes[wend].is_ascii_digit() || self.bytes[wend] == b'_')
        {
            wend += 1;
        }
        // Do not misinterpret floats after `:` (e.g. `1:2.5`).
        if self.bytes.get(wend) == Some(&b'.')
            && wend
                .checked_add(1)
                .and_then(|i| self.bytes.get(i))
                .is_some_and(|b| b.is_ascii_digit())
        {
            return;
        }
        // Do not misinterpret no-space bit-slices (`x[16:4]`, `x[8:0]`) or map entries
        // (`{ 256:8, 1:0 }`) as fixed-width bit literals.
        let prev_kind = self
            .tokens
            .len()
            .checked_sub(2)
            .and_then(|idx| self.tokens.get(idx))
            .map(|t| &t.kind);
        if self.is_colon_separator_context(prev_kind, wend, radix) {
            return;
        }
        let width_slice = self.src.get(wstart..wend).unwrap_or("");
        if width_slice.ends_with('_') {
            // Will be diagnosed as trailing underscore when lexing the width token.
            return;
        }
        let width_clean: String = width_slice.chars().filter(|&c| c != '_').collect();
        let full_span = Span::new(lit_start, wend, lit_line, lit_col);
        let width = match width_clean.parse::<usize>() {
            Ok(w) => w,
            Err(_) => {
                self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("bit literal width ':{width_clean}' is out of range"),
                    span: full_span,
                    hint: Some("use a positive integer bit width".to_string()),
                });
                return;
            }
        };
        if width == 0 {
            self.errors.push(ParseError {
                code: "E_SYN_INVALID_LITERAL".to_string(),
                message: format!("bit literal '{display_raw}:0' must have positive width (> 0)"),
                span: full_span,
                hint: Some("specify a bit width of at least 1".to_string()),
            });
            return;
        }
        let bits_needed = bit_length_of_unsigned(digits, radix);
        if bits_needed > width {
            self.errors.push(ParseError {
                code: "E_SYN_INVALID_LITERAL".to_string(),
                message: format!(
                    "bit literal '{display_raw}:{width}' overflows {width}-bit width (value requires at least {bits_needed} bits)"
                ),
                span: full_span,
                hint: Some(format!(
                    "increase the width suffix to at least ':{bits_needed}' or reduce the literal value"
                )),
            });
        }
    }
}

/// Computes the exact minimum bit length required to represent an unsigned integer
/// given as ASCII digits (without underscores or base prefix) in `radix` (2, 8, 10, or 16).
/// Returns 0 for value 0; for v > 0, returns floor(log2(v)) + 1. Handles arbitrary precision.
fn bit_length_of_unsigned(digits: &str, radix: u32) -> usize {
    let trimmed = digits.trim_start_matches('0');
    if trimmed.is_empty() {
        return 0;
    }
    match radix {
        2 => trimmed.len(),
        8 => {
            let first = trimmed.as_bytes()[0] - b'0';
            let top_bits = (8 - first.leading_zeros()) as usize;
            top_bits + (trimmed.len() - 1) * 3
        }
        16 => {
            let first = hex_nibble(trimmed.as_bytes()[0]);
            let top_bits = (8 - first.leading_zeros()) as usize;
            top_bits + (trimmed.len() - 1) * 4
        }
        10 => {
            if let Ok(v) = u128::from_str_radix(trimmed, 10) {
                return (128 - v.leading_zeros()) as usize;
            }
            let mut limbs: Vec<u32> = Vec::new();
            for b in trimmed.bytes() {
                let mut carry = (b - b'0') as u64;
                for limb in &mut limbs {
                    let cur = (*limb as u64) * 10 + carry;
                    *limb = cur as u32;
                    carry = cur >> 32;
                }
                if carry > 0 {
                    limbs.push(carry as u32);
                }
            }
            let top = *limbs.last().unwrap_or(&0);
            if top == 0 {
                0
            } else {
                (limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
            }
        }
        _ => 0,
    }
}
