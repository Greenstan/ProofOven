use super::scan::Lexer;
use super::token::{Token, TokenKind};
use crate::ast::{ParseError, Span};

impl<'a> Lexer<'a> {
    pub(super) fn lex_lt(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match (self.peek_byte(1), self.peek_byte(2), self.peek_byte(3)) {
            (Some(b'='), Some(b'='), Some(b'>')) => {
                self.advance_n(4);
                self.tokens
                    .push(Token::new(TokenKind::Iff, Span::new(start, self.pos, line, col)));
            }
            (Some(b'-'), Some(b'$'), _) => {
                self.advance_n(3);
                self.tokens.push(Token::new(
                    TokenKind::SampleArrow,
                    Span::new(start, self.pos, line, col),
                ));
            }
            (Some(b'<'), Some(b'<'), _) => {
                self.advance_n(3);
                self.tokens
                    .push(Token::new(TokenKind::RotL, Span::new(start, self.pos, line, col)));
            }
            (Some(b'<'), Some(b'='), _) => {
                self.advance_n(3);
                self.tokens
                    .push(Token::new(TokenKind::ShlEq, Span::new(start, self.pos, line, col)));
            }
            (Some(b'-'), _, _) => {
                self.advance_n(2);
                self.tokens.push(Token::new(
                    TokenKind::LeftArrow,
                    Span::new(start, self.pos, line, col),
                ));
            }
            (Some(b'<'), _, _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::Shl, Span::new(start, self.pos, line, col)));
            }
            (Some(b'='), _, _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::Le, Span::new(start, self.pos, line, col)));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Lt, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_gt(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match (self.peek_byte(1), self.peek_byte(2)) {
            (Some(b'>'), Some(b'>')) => {
                self.advance_n(3);
                self.tokens
                    .push(Token::new(TokenKind::RotR, Span::new(start, self.pos, line, col)));
            }
            (Some(b'>'), Some(b'=')) => {
                self.advance_n(3);
                self.tokens
                    .push(Token::new(TokenKind::ShrEq, Span::new(start, self.pos, line, col)));
            }
            (Some(b'>'), _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::Shr, Span::new(start, self.pos, line, col)));
            }
            (Some(b'='), _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::Ge, Span::new(start, self.pos, line, col)));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Gt, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_minus(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match self.peek_byte(1) {
            Some(b'>') => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::Arrow, Span::new(start, self.pos, line, col)));
            }
            Some(b'=') => {
                self.advance_n(2);
                self.tokens.push(Token::new(
                    TokenKind::MinusEq,
                    Span::new(start, self.pos, line, col),
                ));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Minus, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_plus(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'=') {
            self.advance_n(2);
            self.tokens
                .push(Token::new(TokenKind::PlusEq, Span::new(start, self.pos, line, col)));
        } else {
            self.advance_n(1);
            self.tokens
                .push(Token::new(TokenKind::Plus, Span::new(start, self.pos, line, col)));
        }
    }

    pub(super) fn lex_star(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'=') {
            self.advance_n(2);
            self.tokens
                .push(Token::new(TokenKind::StarEq, Span::new(start, self.pos, line, col)));
        } else {
            self.advance_n(1);
            self.tokens
                .push(Token::new(TokenKind::Star, Span::new(start, self.pos, line, col)));
        }
    }

    pub(super) fn lex_slash(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'=') {
            self.advance_n(2);
            self.tokens.push(Token::new(
                TokenKind::SlashEq,
                Span::new(start, self.pos, line, col),
            ));
        } else {
            self.advance_n(1);
            self.tokens
                .push(Token::new(TokenKind::Slash, Span::new(start, self.pos, line, col)));
        }
    }

    pub(super) fn lex_percent(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'=') {
            self.advance_n(2);
            self.tokens.push(Token::new(
                TokenKind::PercentEq,
                Span::new(start, self.pos, line, col),
            ));
        } else {
            self.advance_n(1);
            self.tokens.push(Token::new(
                TokenKind::Percent,
                Span::new(start, self.pos, line, col),
            ));
        }
    }

    pub(super) fn lex_eq(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match (self.peek_byte(1), self.peek_byte(2)) {
            (Some(b'='), Some(b'>')) => {
                self.advance_n(3);
                self.tokens
                    .push(Token::new(TokenKind::Implies, Span::new(start, self.pos, line, col)));
            }
            (Some(b'='), Some(b'=')) => {
                self.advance_n(3);
                self.tokens.push(Token::new(
                    TokenKind::IndistPerf,
                    Span::new(start, self.pos, line, col),
                ));
            }
            (Some(b'='), _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::EqEq, Span::new(start, self.pos, line, col)));
            }
            (Some(b'>'), _) => {
                self.advance_n(2);
                self.tokens.push(Token::new(
                    TokenKind::FatArrow,
                    Span::new(start, self.pos, line, col),
                ));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Eq, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_tilde(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match self.peek_byte(1) {
            Some(b'>') => {
                self.advance_n(2);
                self.tokens.push(Token::new(
                    TokenKind::HopArrow,
                    Span::new(start, self.pos, line, col),
                ));
            }
            Some(b'=') => {
                if self.peek_byte(2) == Some(b'_')
                    && self.peek_byte(3) == Some(b'c')
                    && !self.is_ident_continue_at(4)
                {
                    self.advance_n(4);
                    self.tokens.push(Token::new(
                        TokenKind::IndistComp,
                        Span::new(start, self.pos, line, col),
                    ));
                } else if self.peek_byte(2) == Some(b'_')
                    && self.peek_byte(3) == Some(b's')
                    && !self.is_ident_continue_at(4)
                {
                    self.advance_n(4);
                    self.tokens.push(Token::new(
                        TokenKind::IndistStat,
                        Span::new(start, self.pos, line, col),
                    ));
                } else {
                    self.advance_n(2);
                    self.tokens
                        .push(Token::new(TokenKind::Indist, Span::new(start, self.pos, line, col)));
                }
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Tilde, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_pipe(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match self.peek_byte(1) {
            Some(b'|') => {
                self.advance_n(2);
                self.tokens.push(Token::new(
                    TokenKind::PipePipe,
                    Span::new(start, self.pos, line, col),
                ));
            }
            Some(b'>') => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::PipeGt, Span::new(start, self.pos, line, col)));
            }
            Some(b'=') => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::PipeEq, Span::new(start, self.pos, line, col)));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Pipe, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_amp(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        match self.peek_byte(1) {
            Some(b'&') => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::AmpAmp, Span::new(start, self.pos, line, col)));
            }
            Some(b'=') => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::AmpEq, Span::new(start, self.pos, line, col)));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Amp, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_bang(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'=') {
            self.advance_n(2);
            self.tokens
                .push(Token::new(TokenKind::NotEq, Span::new(start, self.pos, line, col)));
        } else {
            self.advance_n(1);
            self.tokens
                .push(Token::new(TokenKind::Bang, Span::new(start, self.pos, line, col)));
        }
    }

    pub(super) fn lex_dot(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        let prev_ends_expr = matches!(
            self.tokens.last().map(|t| &t.kind),
            Some(
                TokenKind::Ident(_)
                    | TokenKind::Int { .. }
                    | TokenKind::Float { .. }
                    | TokenKind::Str(_)
                    | TokenKind::HexBytes(_)
                    | TokenKind::True
                    | TokenKind::False
                    | TokenKind::RParen
                    | TokenKind::RBracket
                    | TokenKind::RBrace
                    | TokenKind::Forall
                    | TokenKind::Exists
            )
        );
        if !prev_ends_expr && self.peek_byte(1).is_some_and(|b| b.is_ascii_digit()) {
            self.advance_n(1); // leading '.'
            let fstart = self.pos;
            while self.pos < self.bytes.len()
                && (self.bytes[self.pos].is_ascii_digit() || self.bytes[self.pos] == b'_')
            {
                self.pos += 1;
                self.col += 1;
            }
            let frac = &self.src[fstart..self.pos];
            if frac.ends_with('_') {
                self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("trailing '_' is not allowed in numeric literal '.{frac}'"),
                    span: Span::new(start, self.pos, line, col),
                    hint: Some("remove the trailing underscore".to_string()),
                });
                return;
            }
            if matches!(self.bytes.get(self.pos), Some(b'e') | Some(b'E')) {
                let next1 = self.peek_byte(1);
                let next2 = self.peek_byte(2);
                let has_exp = next1.is_some_and(|b| b.is_ascii_digit())
                    || (matches!(next1, Some(b'+') | Some(b'-'))
                        && next2.is_some_and(|b| b.is_ascii_digit()));
                if has_exp {
                    self.pos += 1;
                    self.col += 1;
                    if matches!(self.bytes.get(self.pos), Some(b'+') | Some(b'-')) {
                        self.pos += 1;
                        self.col += 1;
                    }
                    while self.pos < self.bytes.len()
                        && (self.bytes[self.pos].is_ascii_digit()
                            || self.bytes[self.pos] == b'_')
                    {
                        self.pos += 1;
                        self.col += 1;
                    }
                }
            }
            let raw = &self.src[start..self.pos];
            let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
            let normalized = format!("0{cleaned}");
            let span = Span::new(start, self.pos, line, col);
            match normalized.parse::<f64>() {
                Ok(value) if value.is_finite() => self
                    .tokens
                    .push(Token::new(TokenKind::Float { raw: cleaned, value }, span)),
                Ok(_) => self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("float literal '{raw}' is out of range"),
                    span,
                    hint: Some("use a finite float literal".to_string()),
                }),
                Err(_) => self.errors.push(ParseError {
                    code: "E_SYN_INVALID_LITERAL".to_string(),
                    message: format!("invalid float literal '{raw}'"),
                    span,
                    hint: None,
                }),
            }
            return;
        }
        match (self.peek_byte(1), self.peek_byte(2)) {
            (Some(b'.'), Some(b'=')) => {
                self.advance_n(3);
                self.tokens.push(Token::new(
                    TokenKind::DotDotEq,
                    Span::new(start, self.pos, line, col),
                ));
            }
            (Some(b'.'), _) => {
                self.advance_n(2);
                self.tokens
                    .push(Token::new(TokenKind::DotDot, Span::new(start, self.pos, line, col)));
            }
            _ => {
                self.advance_n(1);
                self.tokens
                    .push(Token::new(TokenKind::Dot, Span::new(start, self.pos, line, col)));
            }
        }
    }

    pub(super) fn lex_caret(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        self.advance_n(1);
        self.tokens
            .push(Token::new(TokenKind::Caret, Span::new(start, self.pos, line, col)));
    }

    pub(super) fn lex_at(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        if self.peek_byte(1) == Some(b'>') {
            self.advance_n(2);
            self.tokens.push(Token::new(
                TokenKind::SeqComp,
                Span::new(start, self.pos, line, col),
            ));
        } else {
            self.advance_n(1);
            self.tokens
                .push(Token::new(TokenKind::At, Span::new(start, self.pos, line, col)));
        }
    }
}
