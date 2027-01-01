use crate::ast::{ParseError, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Layout
    Indent,
    Dedent,
    Newline,
    Eof,

    // Identifiers & literals
    Ident(String),
    Int { raw: String, radix: u32 },
    Float { raw: String, value: f64 },
    Str(String),
    HexBytes(Vec<u8>),

    // The 26 hard keywords
    Import,
    Module,
    Fn,
    If,
    Then,
    Else,
    Match,
    For,
    While,
    Loop,
    Break,
    Continue,
    In,
    Return,
    Verify,
    Abort,
    Send,
    Recv,
    And,
    Or,
    Not,
    Xor,
    True,
    False,
    Forall,
    Exists,

    // Multi-char operators & arrows
    SampleArrow, // <-$ or ←$
    LeftArrow,   // <- or ←
    Arrow,       // -> or →
    FatArrow,    // =>
    Implies,     // ==> or ⇒
    Iff,         // <==> or ⇔
    HopArrow,    // ~>
    Indist,      // ~= or ≈
    IndistComp,  // ~=_c or ≈_c
    IndistStat,  // ~=_s or ≈_s
    IndistPerf,  // === or ≡
    RotL,        // <<< or ⋘
    RotR,        // >>> or ⋙
    Shl,         // <<
    Shr,         // >>
    PipePipe,    // || or ‖
    AmpAmp,      // && or ∧
    Le,          // <= or ≤
    Ge,          // >= or ≥
    EqEq,        // ==
    NotEq,       // != or ≠
    DotDotEq,    // ..=
    DotDot,      // ..
    SeqComp,     // @> or ∘
    PipeGt,      // |>
    PlusEq,      // +=
    MinusEq,     // -=
    StarEq,      // *=
    SlashEq,     // /=
    PercentEq,   // %=
    XorEq,       // xor= or ⊕=
    AmpEq,       // &=
    PipeEq,      // |=
    ShlEq,       // <<=
    ShrEq,       // >>=

    // Single-char operators & punctuation
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    Tilde,
    Bang,
    Eq,
    Lt,
    Gt,
    Amp,
    Pipe,
    At,
    Colon,
    Semicolon,
    Comma,
    Dot,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
}

impl TokenKind {
    pub fn describe(&self) -> &'static str {
        match self {
            TokenKind::Indent => "indentation",
            TokenKind::Dedent => "dedent",
            TokenKind::Newline => "newline",
            TokenKind::Eof => "end of file",
            TokenKind::Ident(_) => "identifier",
            TokenKind::Int { .. } => "integer literal",
            TokenKind::Float { .. } => "float literal",
            TokenKind::Str(_) => "string literal",
            TokenKind::HexBytes(_) => "hex byte literal",
            TokenKind::Import => "'import'",
            TokenKind::Module => "'module'",
            TokenKind::Fn => "'fn'",
            TokenKind::If => "'if'",
            TokenKind::Then => "'then'",
            TokenKind::Else => "'else'",
            TokenKind::Match => "'match'",
            TokenKind::For => "'for'",
            TokenKind::While => "'while'",
            TokenKind::Loop => "'loop'",
            TokenKind::Break => "'break'",
            TokenKind::Continue => "'continue'",
            TokenKind::In => "'in'",
            TokenKind::Return => "'return'",
            TokenKind::Verify => "'verify'",
            TokenKind::Abort => "'abort'",
            TokenKind::Send => "'send'",
            TokenKind::Recv => "'recv'",
            TokenKind::And => "'and'",
            TokenKind::Or => "'or'",
            TokenKind::Not => "'not'",
            TokenKind::Xor => "'xor'",
            TokenKind::True => "'true'",
            TokenKind::False => "'false'",
            TokenKind::Forall => "'forall'",
            TokenKind::Exists => "'exists'",
            TokenKind::SampleArrow => "'<-$'",
            TokenKind::LeftArrow => "'<-'",
            TokenKind::Arrow => "'->'",
            TokenKind::FatArrow => "'=>'",
            TokenKind::Implies => "'==>'",
            TokenKind::Iff => "'<==>'",
            TokenKind::HopArrow => "'~>'",
            TokenKind::Indist => "'~='",
            TokenKind::IndistComp => "'~=_c'",
            TokenKind::IndistStat => "'~=_s'",
            TokenKind::IndistPerf => "'==='",
            TokenKind::RotL => "'<<<'",
            TokenKind::RotR => "'>>>'",
            TokenKind::Shl => "'<<'",
            TokenKind::Shr => "'>>'",
            TokenKind::PipePipe => "'||'",
            TokenKind::AmpAmp => "'&&'",
            TokenKind::Le => "'<='",
            TokenKind::Ge => "'>='",
            TokenKind::EqEq => "'=='",
            TokenKind::NotEq => "'!='",
            TokenKind::DotDotEq => "'..='",
            TokenKind::DotDot => "'..'",
            TokenKind::SeqComp => "'@>'",
            TokenKind::PipeGt => "'|>'",
            TokenKind::PlusEq => "'+='",
            TokenKind::MinusEq => "'-='",
            TokenKind::StarEq => "'*='",
            TokenKind::SlashEq => "'/='",
            TokenKind::PercentEq => "'%='",
            TokenKind::XorEq => "'xor='",
            TokenKind::AmpEq => "'&='",
            TokenKind::PipeEq => "'|='",
            TokenKind::ShlEq => "'<<='",
            TokenKind::ShrEq => "'>>='",
            TokenKind::Plus => "'+'",
            TokenKind::Minus => "'-'",
            TokenKind::Star => "'*'",
            TokenKind::Slash => "'/'",
            TokenKind::Percent => "'%'",
            TokenKind::Caret => "'^'",
            TokenKind::Tilde => "'~'",
            TokenKind::Bang => "'!'",
            TokenKind::Eq => "'='",
            TokenKind::Lt => "'<'",
            TokenKind::Gt => "'>'",
            TokenKind::Amp => "'&'",
            TokenKind::Pipe => "'|'",
            TokenKind::At => "'@'",
            TokenKind::Colon => "':'",
            TokenKind::Semicolon => "';'",
            TokenKind::Comma => "','",
            TokenKind::Dot => "'.'",
            TokenKind::LParen => "'('",
            TokenKind::RParen => "')'",
            TokenKind::LBracket => "'['",
            TokenKind::RBracket => "']'",
            TokenKind::LBrace => "'{'",
            TokenKind::RBrace => "'}'",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl Token {
    pub fn new(kind: TokenKind, span: Span) -> Self {
        Self { kind, span }
    }
}

pub fn tokenize(source: &str) -> Result<Vec<Token>, Vec<ParseError>> {
    let mut lexer = Lexer::new(source);
    lexer.run();
    if lexer.errors.is_empty() {
        Ok(lexer.tokens)
    } else {
        Err(lexer.errors)
    }
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
    at_line_start: bool,
    indent_stack: Vec<usize>,
    bracket_depth: usize,
    tokens: Vec<Token>,
    errors: Vec<ParseError>,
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
            bracket_depth: 0,
            tokens: Vec::with_capacity(src.len() / 6 + 16),
            errors: Vec::new(),
        }
    }

    fn run(&mut self) {
        while self.pos < self.bytes.len() {
            if self.at_line_start && self.bracket_depth == 0 {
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
                    self.bracket_depth += 1;
                }
                b')' => {
                    self.emit_single(TokenKind::RParen);
                    self.bracket_depth = self.bracket_depth.saturating_sub(1);
                }
                b'[' => {
                    self.emit_single(TokenKind::LBracket);
                    self.bracket_depth += 1;
                }
                b']' => {
                    self.emit_single(TokenKind::RBracket);
                    self.bracket_depth = self.bracket_depth.saturating_sub(1);
                }
                b'{' => {
                    self.emit_single(TokenKind::LBrace);
                    self.bracket_depth += 1;
                }
                b'}' => {
                    self.emit_single(TokenKind::RBrace);
                    self.bracket_depth = self.bracket_depth.saturating_sub(1);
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
                // Remain at_line_start if block comment ended right at newline/spaces.
                return false;
            }
            _ => {}
        }

        self.at_line_start = false;
        let current = *self.indent_stack.last().unwrap_or(&0);
        let span = Span::new(line_start_pos, self.pos, line_num, 1);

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
        if self.bracket_depth == 0 {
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
            self.pos += 1;
            self.col += 1;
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
                let ch = self.next_char();
                let _ = ch;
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

    fn lex_string(&mut self) {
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
                    let esc = self.next_char();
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
                                let hex = &self.src[hex_start..self.pos];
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
                    value.push(self.next_char());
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

    fn lex_number(&mut self) {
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
        let wstart = self.pos + 1;
        let Some(&first) = self.bytes.get(wstart) else {
            return;
        };
        if !first.is_ascii_digit() {
            return;
        }
        // Do not misinterpret map entries like `0x03:0x04` or `1:0b10` as width suffixes.
        if first == b'0'
            && matches!(
                self.bytes.get(wstart + 1),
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
            && self.bytes.get(wend + 1).is_some_and(|b| b.is_ascii_digit())
        {
            return;
        }
        let width_slice = &self.src[wstart..wend];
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

    fn lex_ident_ascii(&mut self) {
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
                            let _ = self.next_char();
                        }
                        content_end = self.pos;
                    }
                    b if b >= 0x80 => {
                        let _ = self.next_char();
                        content_end = self.pos;
                    }
                    _ => {
                        self.pos += 1;
                        self.col += 1;
                        content_end = self.pos;
                    }
                }
            }
            let content = &self.src[content_start..content_end];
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
            && self.bytes.get(self.pos + 1) != Some(&b'=')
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

    fn lex_hex_bytes(&mut self, start: usize, start_line: usize, start_col: usize) {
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
                    let ch = self.next_char();
                    had_invalid = true;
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

    fn lex_lt(&mut self) {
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

    fn lex_gt(&mut self) {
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

    fn lex_minus(&mut self) {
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

    fn lex_plus(&mut self) {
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

    fn lex_star(&mut self) {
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

    fn lex_slash(&mut self) {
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

    fn lex_percent(&mut self) {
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

    fn lex_eq(&mut self) {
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

    fn lex_tilde(&mut self) {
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

    fn lex_pipe(&mut self) {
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

    fn lex_amp(&mut self) {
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

    fn lex_bang(&mut self) {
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

    fn lex_dot(&mut self) {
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

    fn lex_caret(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        self.advance_n(1);
        self.tokens
            .push(Token::new(TokenKind::Caret, Span::new(start, self.pos, line, col)));
    }

    fn lex_at(&mut self) {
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

    fn lex_unicode(&mut self) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        let ch = self.next_char();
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
                    && self.bytes.get(self.pos + 1) != Some(&b'=')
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
                while self.pos < self.bytes.len() {
                    let next = self.src[self.pos..].chars().next().unwrap();
                    if next.is_alphanumeric() || next == '_' {
                        self.pos += next.len_utf8();
                        self.col += 1;
                    } else {
                        break;
                    }
                }
                keyword_or_ident(&self.src[start..self.pos])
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

    fn emit_single(&mut self, kind: TokenKind) {
        let start = self.pos;
        let line = self.line;
        let col = self.col;
        self.pos += 1;
        self.col += 1;
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos, line, col)));
    }

    fn peek_byte(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn is_ident_continue_at(&self, offset: usize) -> bool {
        let idx = self.pos + offset;
        if idx >= self.bytes.len() {
            return false;
        }
        let b = self.bytes[idx];
        if b < 0x80 {
            b.is_ascii_alphanumeric() || b == b'_'
        } else {
            self.src[idx..]
                .chars()
                .next()
                .is_some_and(|c| c.is_alphanumeric())
        }
    }

    fn advance_ascii(&mut self, _b: u8) {
        self.pos += 1;
        self.col += 1;
    }

    fn advance_n(&mut self, n: usize) {
        self.pos += n;
        self.col += n;
    }

    fn next_char(&mut self) -> char {
        let ch = self.src[self.pos..].chars().next().unwrap();
        self.pos += ch.len_utf8();
        self.col += 1;
        ch
    }
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => 0,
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

/// Exactly the 26 hard reserved keywords from `crate::keywords::HARD_KEYWORDS`.
/// All contextual keywords remain `TokenKind::Ident`.
pub fn keyword_or_ident(text: &str) -> TokenKind {
    crate::keywords::hard_keyword_token(text)
        .unwrap_or_else(|| TokenKind::Ident(text.to_string()))
}
