use crate::ast::*;
use crate::lexer::{tokenize, Token, TokenKind};

const MAX_PARSE_DEPTH: usize = 256;

pub fn parse(source: &str) -> Result<SourceFile, Vec<ParseError>> {
    let tokens = tokenize(source)?;
    let mut parser = Parser::new(tokens, source);
    let items = parser.parse_source_file();
    if parser.errors.is_empty() {
        Ok(SourceFile {
            items,
            source: source.to_string(),
        })
    } else {
        Err(parser.errors)
    }
}

pub fn parse_expr(source: &str) -> Result<Spanned<Expr>, Vec<ParseError>> {
    let tokens = tokenize(source)?;
    let mut parser = Parser::new(tokens, source);
    parser.skip_layout();
    let expr = parser.parse_expr();
    parser.skip_layout();
    if !parser.is_eof() && !parser.nesting_limit_hit {
        let tok = parser.peek().clone();
        parser.error_at(
            tok.span,
            format!("unexpected trailing token {}", tok.kind.describe()),
            None,
        );
    }
    if parser.errors.is_empty() {
        Ok(expr)
    } else {
        Err(parser.errors)
    }
}

struct Parser<'a> {
    tokens: Vec<Token>,
    pos: usize,
    src: &'a str,
    errors: Vec<ParseError>,
    stop_before_pipe_loss: bool,
    stop_before_by: bool,
    stop_before_comp_close: Option<TokenKind>,
    in_braced_block: bool,
    in_proto_block: bool,
    depth: usize,
    nesting_limit_hit: bool,
    pending_cohorts: Vec<Spanned<CohortDecl>>,
}

impl<'a> Parser<'a> {
    fn new(tokens: Vec<Token>, src: &'a str) -> Self {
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

    fn enter_nesting(&mut self, span: Span, what: &str) -> bool {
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

    fn leave_nesting(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    // ------------------------------------------------------------------
    // Token helpers
    // ------------------------------------------------------------------

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn peek_at(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or_else(|| self.tokens.last().unwrap())
    }

    fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            Span::default()
        }
    }

    fn prev_kind(&self) -> Option<&TokenKind> {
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
    fn require_stmt_terminator(&mut self, errs_before: usize) {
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
    fn finish_inline_stmt(&mut self, errs_before: usize, allow_else: bool) -> bool {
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

    fn is_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, kind: &TokenKind) -> bool {
        std::mem::discriminant(&self.peek().kind) == std::mem::discriminant(kind)
    }

    fn check_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == kw)
    }

    fn check_kw_at(&self, offset: usize, kw: &str) -> bool {
        matches!(&self.peek_at(offset).kind, TokenKind::Ident(s) if s == kw)
    }

    fn eat(&mut self, kind: &TokenKind) -> Option<Token> {
        if self.check(kind) {
            Some(self.advance())
        } else {
            None
        }
    }

    fn eat_kw(&mut self, kw: &str) -> Option<Token> {
        if self.check_kw(kw) {
            Some(self.advance())
        } else {
            None
        }
    }

    fn expect(&mut self, kind: TokenKind, expected_desc: &str) -> Option<Token> {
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

    fn expect_ident(&mut self, what: &str) -> Option<Spanned<String>> {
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
    fn eat_field_name(&mut self) -> Option<Spanned<String>> {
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

    fn skip_newlines(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semicolon) {
            self.advance();
        }
    }

    fn skip_layout(&mut self) {
        while matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semicolon | TokenKind::Indent | TokenKind::Dedent
        ) {
            self.advance();
        }
    }

    fn eat_stmt_end(&mut self) {
        while matches!(self.peek().kind, TokenKind::Newline | TokenKind::Semicolon) {
            self.advance();
        }
    }

    fn at_line_end(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::Eof | TokenKind::RBrace
        )
    }

    fn error_at(&mut self, span: Span, message: String, hint: Option<String>) {
        self.error_code_at("E_SYN_UNEXPECTED_TOKEN", span, message, hint);
    }

    fn error_code_at(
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

    fn sync_to_next_stmt(&mut self) {
        while !self.is_eof() {
            match self.peek().kind {
                TokenKind::Newline | TokenKind::Semicolon => {
                    self.advance();
                    break;
                }
                TokenKind::Dedent | TokenKind::RBrace => break,
                _ => {
                    self.advance();
                }
            }
        }
    }

    fn slice_tokens_text(&self, start_byte: usize, end_byte: usize) -> String {
        let s = start_byte.min(self.src.len());
        let e = end_byte.max(s).min(self.src.len());
        self.src[s..e].trim().to_string()
    }

    fn is_pipe_loss_at(&self, offset: usize) -> bool {
        matches!(self.peek_at(offset).kind, TokenKind::Pipe)
            && self.check_kw_at(offset + 1, "loss")
            && matches!(self.peek_at(offset + 2).kind, TokenKind::Colon)
    }

    // ------------------------------------------------------------------
    // Top-level
    // ------------------------------------------------------------------

    fn parse_source_file(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.is_eof() && !self.nesting_limit_hit {
            if matches!(self.peek().kind, TokenKind::Dedent) {
                self.advance();
                continue;
            }
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(decl) = self.parse_top_decl() {
                items.push(decl);
                self.require_stmt_terminator(errs_before);
            } else {
                self.eat_stmt_end();
            }
            if self.pos == before && !self.is_eof() {
                let tok = self.advance();
                self.error_at(
                    tok.span,
                    format!("unexpected token {}", tok.kind.describe()),
                    None,
                );
            }
        }
        items
    }

    fn parse_top_decl(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if !attrs.is_empty() {
            self.skip_newlines();
        }

        // Check hard keywords first.
        match &self.peek().kind {
            TokenKind::Import if attrs.is_empty() || attrs.iter().all(is_file_allow_attr) => {
                return self.parse_import_decl(start);
            }
            TokenKind::Module => return self.parse_module_decl(attrs, start),
            TokenKind::Fn => return self.parse_fn_decl(attrs, start),
            _ => {}
        }

        // Check contextual top-level declaration keywords (only when syntactically starting a decl).
        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            match kw.as_str() {
                "level"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.looks_like_level_decl() =>
                {
                    return self.parse_level_decl(start);
                }
                "secparam"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_secparam_decl(start);
                }
                "const"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_const_decl(start);
                }
                "field"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1)
                        && matches!(self.peek_at(2).kind, TokenKind::Eq) =>
                {
                    return self.parse_field_decl(start);
                }
                "type"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_type_alias_decl(start);
                }
                "struct" if self.is_ident_at(1) => {
                    return self.parse_struct_decl(attrs, start);
                }
                "enum" if self.is_ident_at(1) => {
                    return self.parse_enum_decl(attrs, start);
                }
                "algebra" if self.is_ident_at(1) => {
                    return self.parse_algebra_decl(attrs, start);
                }
                "sbox" if self.is_ident_at(1) => {
                    return self.parse_sbox_decl(attrs, start);
                }
                "scheme" if self.is_ident_at(1) => {
                    return self.parse_scheme_decl(attrs, start);
                }
                "impl" if self.is_ident_at(1) => {
                    return self.parse_impl_decl(attrs, start);
                }
                "stub" if self.is_ident_at(1) => {
                    return self.parse_stub_decl(attrs, start);
                }
                "oracle" if self.is_ident_at(1) => {
                    return self.parse_oracle_decl(attrs, start);
                }
                "assumption" if self.is_ident_at(1) => {
                    return self.parse_assumption_decl(attrs, start);
                }
                "reduction" if self.is_ident_at(1) => {
                    return self.parse_reduction_decl(attrs, start);
                }
                "functionality" if self.is_ident_at(1) => {
                    return self.parse_functionality_decl(attrs, start);
                }
                "protocol" if self.is_ident_at(1) => {
                    return self.parse_protocol_decl(attrs, start);
                }
                "zk_tx" | "contract" if self.is_ident_at(1) => {
                    return self.parse_zk_tx_decl(attrs, start);
                }
                "game" if self.is_ident_at(1) => {
                    return self.parse_game_decl(attrs, start);
                }
                "simulator" if self.is_ident_at(1) => {
                    return self.parse_simulator_decl(attrs, start);
                }
                "scenario" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_scenario_decl(attrs, start);
                }
                "detector" if self.is_ident_at(1) => {
                    return self.parse_detector_decl(attrs, start);
                }
                "attack_model" if self.is_ident_at(1) => {
                    return self.parse_attack_model_decl(attrs, start);
                }
                "test" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_test_decl(attrs, start);
                }
                "property" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_property_decl(attrs, start);
                }
                "bench"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Str(_) | TokenKind::Colon | TokenKind::LBrace
                    ) =>
                {
                    return self.parse_bench_decl(attrs, start);
                }
                "sketch" if self.is_ident_at(1) => {
                    return self.parse_sketch_decl(attrs, start);
                }
                "lemma" if self.is_ident_at(1) => {
                    return self.parse_lemma_decl(attrs, start);
                }
                "theorem" if self.is_ident_at(1) => {
                    return self.parse_theorem_decl(attrs, start);
                }
                "refine" if attrs.is_empty() && self.is_ident_at(1) => {
                    return self.parse_refine_decl(start);
                }
                _ => {}
            }
        }

        if !attrs.is_empty() {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "expected declaration after attribute, found {}",
                    tok.kind.describe()
                ),
                None,
            );
            return None;
        }

        let stmt = self.parse_stmt()?;
        let span = stmt.span;
        Some(Spanned::new(TopDecl::Stmt(stmt.node), span))
    }

    fn is_ident_at(&self, offset: usize) -> bool {
        matches!(self.peek_at(offset).kind, TokenKind::Ident(_))
    }

    fn looks_like_level_decl(&self) -> bool {
        self.looks_like_level_decl_at(0)
    }

    fn looks_like_level_decl_at(&self, offset: usize) -> bool {
        matches!(&self.peek_at(offset + 1).kind, TokenKind::Ident(_))
            && matches!(
                self.peek_at(offset + 2).kind,
                TokenKind::Newline
                    | TokenKind::Semicolon
                    | TokenKind::Dedent
                    | TokenKind::RBrace
                    | TokenKind::Eof
            )
    }

    fn is_decl_head_at(&self, offset: usize) -> bool {
        match &self.peek_at(offset).kind {
            TokenKind::Module | TokenKind::Fn | TokenKind::Import | TokenKind::At => true,
            TokenKind::Ident(kw) => match kw.as_str() {
                "level" => self.looks_like_level_decl_at(offset),
                "const" | "secparam" | "type" | "reduction" => self.is_ident_at(offset + 1),
                "field" => {
                    self.is_ident_at(offset + 1)
                        && matches!(self.peek_at(offset + 2).kind, TokenKind::Eq)
                }
                "struct"
                | "enum"
                | "algebra"
                | "sbox"
                | "scheme"
                | "impl"
                | "stub"
                | "oracle"
                | "assumption"
                | "functionality"
                | "protocol"
                | "zk_tx"
                | "contract"
                | "game"
                | "simulator"
                | "scenario"
                | "detector"
                | "attack_model"
                | "test"
                | "property"
                | "bench"
                | "sketch"
                | "lemma"
                | "theorem" => true,
                _ => false,
            },
            _ => false,
        }
    }

    fn looks_like_type_attr_bracket(&self) -> bool {
        if !self.check(&TokenKind::LBracket) {
            return false;
        }
        // Adjacent `[...]` like `Byte[16]`, `Byte[n]`, or `Elem[*]` is always an array type.
        if self.peek().span.start == self.prev_span().end {
            return false;
        }
        // Empty `[]` or `[*]` is an unsized array type.
        if matches!(self.peek_at(1).kind, TokenKind::RBracket | TokenKind::Star) {
            return false;
        }
        let first_ident = match &self.peek_at(1).kind {
            TokenKind::Ident(s) => Some(s.as_str()),
            _ => None,
        };
        let mut depth = 0usize;
        let mut i = 0usize;
        let mut has_comma_or_eq = false;
        let mut has_pipe = false;
        let mut depth1_len = 0usize;
        while self.pos + i < self.tokens.len() {
            match &self.peek_at(i).kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                TokenKind::Comma | TokenKind::Eq if depth == 1 => {
                    has_comma_or_eq = true;
                }
                TokenKind::Pipe if depth == 1 => {
                    has_pipe = true;
                }
                TokenKind::Eof => return false,
                _ => {
                    if depth == 1 {
                        depth1_len += 1;
                    }
                }
            }
            i += 1;
        }
        if depth != 0 || has_pipe {
            return false;
        }
        if has_comma_or_eq {
            return true;
        }
        // Single whitespace-separated attribute like `Byte [constant_time]` or `Byte [device(gpu)]`.
        if let Some(name) = first_ident {
            if is_known_type_attr_name(name) {
                if depth1_len == 1
                    || (i >= 3
                        && matches!(self.peek_at(2).kind, TokenKind::LParen)
                        && matches!(self.peek_at(i - 1).kind, TokenKind::RParen))
                {
                    return true;
                }
            }
        }
        false
    }

    fn looks_like_named_attr_bracket(&self) -> bool {
        if !self.check(&TokenKind::LBracket) {
            return false;
        }
        matches!(self.peek_at(1).kind, TokenKind::Ident(_))
            && matches!(self.peek_at(2).kind, TokenKind::Eq)
    }

    fn looks_like_bracket_attr(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::LBracket) {
            return false;
        }
        // Bracket attributes must start with an identifier (never a literal or nested list).
        if !matches!(self.peek_at(1).kind, TokenKind::Ident(_)) {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        while matches!(self.peek_at(i).kind, TokenKind::Newline) {
                            i += 1;
                        }
                        return self.is_decl_head_at(i)
                            || matches!(self.peek_at(i).kind, TokenKind::LBracket);
                    }
                }
                TokenKind::Pipe if depth == 1 => return false,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    /// Parse a bracket attribute list `[a, b(x), key = val]` and normalize every
    /// comma-separated item into an individual `Attr` with a real `name`.
    fn parse_bracket_attrs(&mut self) -> Vec<Attr> {
        if !self.check(&TokenKind::LBracket) {
            return Vec::new();
        }
        let open_span = self.advance().span; // '['
        let mut attrs = Vec::new();
        while !self.check(&TokenKind::RBracket) && !self.is_eof() {
            let item_start = self.peek().span;
            let arg = self.parse_single_call_arg();
            let item_span = item_start.merge(self.prev_span());
            match arg {
                CallArg {
                    name: Some(key),
                    value,
                } => {
                    attrs.push(Attr {
                        name: key,
                        args: vec![CallArg { name: None, value }],
                        span: item_span,
                    });
                }
                CallArg { name: None, value } => match value.node {
                    Expr::Ident(name) => {
                        attrs.push(Attr {
                            name,
                            args: Vec::new(),
                            span: value.span,
                        });
                    }
                    Expr::Call { callee, args, .. } => {
                        if let Expr::Ident(name) = callee.node {
                            attrs.push(Attr {
                                name,
                                args,
                                span: value.span,
                            });
                        } else {
                            self.error_at(
                                value.span,
                                "expected attribute identifier inside '[...]'".to_string(),
                                None,
                            );
                        }
                    }
                    _ => {
                        self.error_at(
                            value.span,
                            "expected attribute name, call, or 'key = value' inside '[...]'".to_string(),
                            None,
                        );
                    }
                },
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let _close_span = self
            .expect(TokenKind::RBracket, "']'")
            .map(|t| t.span)
            .unwrap_or(open_span);
        attrs
    }

    fn parse_leading_attrs(&mut self) -> Vec<Attr> {
        let mut attrs = Vec::new();
        loop {
            if matches!(self.peek().kind, TokenKind::At) {
                let start = self.advance().span;
                if let Some(name) = self.expect_ident("attribute name") {
                    let args = if self.eat(&TokenKind::LParen).is_some() {
                        let (_, a) = self.parse_call_args_inner();
                        self.expect(TokenKind::RParen, "')'");
                        a
                    } else {
                        Vec::new()
                    };
                    let end = self.prev_span();
                    attrs.push(Attr {
                        name: name.node,
                        args,
                        span: start.merge(end),
                    });
                    self.skip_newlines();
                } else {
                    break;
                }
            } else if self.looks_like_bracket_attr() {
                attrs.extend(self.parse_bracket_attrs());
                self.skip_newlines();
            } else {
                break;
            }
        }
        attrs
    }

    fn parse_inline_bracket_attrs(&mut self) -> Vec<Attr> {
        self.parse_bracket_attrs()
    }

    fn parse_level_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'level'
        let tok = self.expect_ident("rigor level (L0..L3)")?;
        let level = match tok.node.as_str() {
            "L0" => Level::L0,
            "L1" => Level::L1,
            "L2" => Level::L2,
            "L3" => Level::L3,
            other => {
                self.error_at(
                    tok.span,
                    format!("invalid level '{other}'"),
                    Some("expected L0, L1, L2, or L3".to_string()),
                );
                Level::L1
            }
        };
        Some(Spanned::new(TopDecl::Level(level), start.merge(tok.span)))
    }

    fn parse_import_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'import'
        let mut items = Vec::new();
        loop {
            let mut path = Vec::new();
            let mut group = Vec::new();
            let mut alias = None;

            let first = self.expect_ident("module path")?;
            path.push(first.node);
            while self.eat(&TokenKind::Dot).is_some() {
                if self.eat(&TokenKind::LBrace).is_some() {
                    let open_span = self.prev_span();
                    let errs_before = self.errors.len();
                    while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                        if let Some(id) = self.expect_ident("imported item") {
                            group.push(id.node);
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let close_span = self
                        .expect(TokenKind::RBrace, "'}'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());
                    if group.is_empty() && self.errors.len() == errs_before {
                        self.error_at(
                            open_span.merge(close_span),
                            "empty import group `{}`".to_string(),
                            Some(
                                "List at least one symbol inside `{...}` or remove the brace group."
                                    .to_string(),
                            ),
                        );
                    }
                    break;
                } else if let Some(seg) = self.eat_field_name() {
                    path.push(seg.node);
                } else {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected identifier or '{{' after '.', found {}", tok.kind.describe()),
                        None,
                    );
                    break;
                }
            }
            if group.is_empty() && self.eat_kw("as").is_some() {
                alias = self.expect_ident("import alias").map(|s| s.node);
            }
            items.push(ImportItem { path, group, alias });
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        Some(Spanned::new(
            TopDecl::Import(items),
            start.merge(self.prev_span()),
        ))
    }

    fn parse_module_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'module'
        let name = self.expect_ident("module name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let body = self.parse_top_decl_block();
        Some(Spanned::new(
            TopDecl::Module {
                attrs,
                name,
                params,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_top_decl_block(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(d) = self.parse_top_decl() {
                    items.push(d);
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
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(d) = self.parse_top_decl() {
                        items.push(d);
                        self.require_stmt_terminator(errs_before);
                    } else {
                        self.eat_stmt_end();
                    }
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        if self.errors.len() == errs_before {
                            let tok = self.peek().clone();
                            self.error_at(
                                tok.span,
                                format!("unexpected token {}", tok.kind.describe()),
                                Some("Expected a statement; remove this token or fix the syntax.".to_string()),
                            );
                        }
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(d) = self.parse_top_decl() {
                    items.push(d);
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

    fn parse_secparam_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'secparam'
        let name_tok = self.expect_ident("security parameter name")?;
        let name = name_tok.node;
        let default = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "`secparam {name}` requires an explicit default value (e.g. `secparam {name} = 128`)"
                ),
                Some(format!("Write `secparam {name} = <value>`; omitting the default silently assumed 128.")),
            );
            None
        };
        Some(Spanned::new(
            TopDecl::SecParam { name, default },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_const_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'const'
        let name = self.expect_ident("constant name")?.node;
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Some(Spanned::new(
            TopDecl::Const { name, ty, value },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_field_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'field'
        let name = self.expect_ident("field name")?.node;
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Some(Spanned::new(
            TopDecl::Const {
                name,
                ty: None,
                value,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_type_alias_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'type'
        let name = self.expect_ident("type name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let target = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        Some(Spanned::new(
            TopDecl::TypeAlias {
                name,
                params,
                target,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_struct_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'struct'
        let name = self.expect_ident("struct name")?.node;
        let mut fields = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                if let Some(fname) = self.expect_ident("field name") {
                    self.expect(TokenKind::Colon, "':'");
                    let fty = self.parse_type();
                    fields.push((fname.node, fty));
                } else {
                    break;
                }
                if self.eat(&TokenKind::Comma).is_none() {
                    self.eat(&TokenKind::Semicolon);
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    if let Some(fname) = self.expect_ident("field name") {
                        self.expect(TokenKind::Colon, "':'");
                        let fty = self.parse_type();
                        fields.push((fname.node, fty));
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        Some(Spanned::new(
            TopDecl::Struct {
                attrs,
                name,
                fields,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_enum_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'enum'
        let name = self.expect_ident("enum name")?.node;
        let mut variants = Vec::new();
        let parse_variant = |p: &mut Parser<'_>| -> Option<(String, Vec<TypeExpr>)> {
            p.eat(&TokenKind::Pipe);
            let vname = p.expect_ident("variant name")?.node;
            let mut tys = Vec::new();
            if p.eat(&TokenKind::LParen).is_some() {
                while !p.check(&TokenKind::RParen) && !p.is_eof() {
                    tys.push(p.parse_type());
                    if p.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                p.expect(TokenKind::RParen, "')'");
            }
            Some((vname, tys))
        };

        let errs_before = self.errors.len();
        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                if let Some(v) = parse_variant(self) {
                    variants.push(v);
                } else {
                    break;
                }
                self.eat(&TokenKind::Comma);
                self.eat(&TokenKind::Semicolon);
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    if let Some(v) = parse_variant(self) {
                        variants.push(v);
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        if variants.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                start.merge(self.prev_span()),
                format!("enum `{name}` must declare at least one variant"),
                Some(format!("Add at least one variant inside `enum {name}:`.")),
            );
        }
        Some(Spanned::new(
            TopDecl::Enum {
                attrs,
                name,
                variants,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_algebra_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'algebra'
        let name = self.expect_ident("algebra name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut bounds = Vec::new();
        let mut alias = None;
        let mut body = Vec::new();
        let mut had_colon_or_brace = false;
        let errs_before = self.errors.len();

        if self.eat(&TokenKind::Eq).is_some() {
            alias = Some(self.parse_type());
        } else if self.check(&TokenKind::Colon) {
            had_colon_or_brace = true;
            // Either `algebra G : PrimeOrderGroup(lambda)` (bound) or `algebra G:\n  ...` (body).
            if matches!(self.peek_at(1).kind, TokenKind::Newline) {
                body = self.parse_top_decl_block();
            } else {
                self.advance(); // ':'
                let bound_start = self.peek().span.start;
                let _ = self.parse_type();
                let bound_end = self.prev_span().end;
                let bound_text = self.slice_tokens_text(bound_start, bound_end);
                if !bound_text.trim().is_empty() && bound_end > bound_start {
                    bounds.push(bound_text);
                }
                while self.eat(&TokenKind::Plus).is_some() || self.eat(&TokenKind::Comma).is_some() {
                    let bs = self.peek().span.start;
                    let _ = self.parse_type();
                    let be = self.prev_span().end;
                    let bt = self.slice_tokens_text(bs, be);
                    if !bt.trim().is_empty() && be > bs {
                        bounds.push(bt);
                    }
                }
                if self.eat(&TokenKind::Eq).is_some() {
                    alias = Some(self.parse_type());
                } else if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
                    body = self.parse_top_decl_block();
                }
            }
        } else if self.check(&TokenKind::LBrace) {
            had_colon_or_brace = true;
            body = self.parse_top_decl_block();
        }

        if had_colon_or_brace
            && bounds.is_empty()
            && alias.is_none()
            && body.is_empty()
            && self.errors.len() == errs_before
        {
            self.error_at(
                start.merge(self.prev_span()),
                format!("algebra `{name}` declaration requires a bound, alias, or non-empty body"),
                Some(format!(
                    "Write `algebra {name} : PrimeOrderGroup(lambda)` or `algebra {name} = Ristretto255`."
                )),
            );
        }

        Some(Spanned::new(
            TopDecl::Algebra {
                attrs,
                name,
                params,
                bounds,
                alias,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_sbox_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'sbox'
        let name = self.expect_ident("sbox name")?.node;
        let params_span_start = self.peek().span;
        let params = self.parse_param_list();
        let param_count = params.len();
        let mut params_iter = params.into_iter();
        let param = params_iter.next().unwrap_or(Param {
            name: "x".to_string(),
            ty: None,
            default: None,
            is_secparam: false,
            is_const: false,
        });
        if param_count > 1 {
            let params_span_end = self.prev_span();
            self.error_at(
                params_span_start.merge(params_span_end),
                format!(
                    "sbox `{name}` accepts exactly one parameter, found {param_count}"
                ),
                Some("Declare an sbox with a single parameter, e.g. `sbox S(x: Byte) -> Byte = [...]`.".to_string()),
            );
        }
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        attrs.extend(self.parse_inline_bracket_attrs());
        // DCL-14: parse (and preserve) the optional `where` binding list. Each
        // binding is `name = expr`; the final `=` introducing the table/body is
        // left unconsumed so `where x = 5 = [...]` is not misparsed.
        let mut where_binds: Vec<(String, Spanned<Expr>)> = Vec::new();
        if self.eat_kw("where").is_some() {
            loop {
                let Some(bname) = self.expect_ident("where binding name") else {
                    break;
                };
                self.expect(TokenKind::Eq, "'=' in `where` binding");
                let value = self.parse_expr();
                if where_binds.iter().any(|(n, _)| n == &bname.node) {
                    self.error_at(
                        bname.span.merge(value.span),
                        format!("duplicate `where` binding `{}` in sbox `{name}`", bname.node),
                        Some("Rename or remove the duplicate sbox `where` binding.".to_string()),
                    );
                }
                where_binds.push((bname.node, value));
                if self.eat(&TokenKind::Comma).is_some() {
                    continue;
                }
                break;
            }
        }
        let mut table = None;
        let mut body = Vec::new();
        if self.eat(&TokenKind::Eq).is_some() {
            if self.eat(&TokenKind::LBracket).is_some() {
                let mut elems = Vec::new();
                while !self.check(&TokenKind::RBracket) && !self.is_eof() {
                    elems.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RBracket, "']'");
                table = Some(elems);
            } else {
                let expr = self.parse_expr();
                let sp = expr.span;
                body.push(Spanned::new(Stmt::Expr(expr), sp));
            }
        } else {
            body = self.parse_stmt_block();
        }
        Some(Spanned::new(
            TopDecl::SBox {
                attrs,
                name,
                param,
                ret,
                where_binds,
                table,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_scheme_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'scheme'
        let name = self.expect_ident("scheme name")?.node;
        if self.eat(&TokenKind::Eq).is_some() {
            let value = self.parse_expr();
            if !matches!(
                value.node,
                Expr::Ident(_) | Expr::Field { .. } | Expr::Call { .. }
            ) {
                self.error_at(
                    value.span,
                    format!(
                        "scheme alias `{name}` must refer to a scheme name, path, or instantiation"
                    ),
                    Some(format!("Write `scheme {name} = BaseScheme`")),
                );
            }
            return Some(Spanned::new(
                TopDecl::SchemeAlias { attrs, name, value },
                start.merge(self.prev_span()),
            ));
        }
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut kinds = Vec::new();
        let mut bounds = Vec::new();
        if self.eat_kw("is").is_some() {
            self.parse_scheme_kind_list(&mut kinds);
        } else if self.looks_like_legacy_scheme_bounds() {
            self.advance(); // ':'
            self.parse_scheme_kind_list(&mut bounds);
        }
        let body = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_scheme_body()
        } else if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            self.parse_indented_scheme_members()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Scheme {
                attrs,
                name,
                params,
                kinds,
                bounds,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn looks_like_legacy_scheme_bounds(&self) -> bool {
        if !self.check(&TokenKind::Colon) {
            return false;
        }
        let mut i = 1usize;
        let mut bound_count = 0usize;
        let mut had_parens = false;
        loop {
            if !matches!(self.peek_at(i).kind, TokenKind::Ident(_)) {
                return false;
            }
            bound_count += 1;
            i += 1;
            if matches!(self.peek_at(i).kind, TokenKind::LParen) {
                had_parens = true;
                let mut depth = 0usize;
                loop {
                    match self.peek_at(i).kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        TokenKind::Newline | TokenKind::Eof => return false,
                        _ => {}
                    }
                    i += 1;
                }
            }
            if matches!(self.peek_at(i).kind, TokenKind::Plus) {
                i += 1;
            } else {
                break;
            }
        }
        match self.peek_at(i).kind {
            TokenKind::Colon => {
                // Distinguish `scheme Bad : PrimeOrderGroup(lambda):\n` from an inline
                // shorthand method `scheme S: encrypt(x): return x`.
                if had_parens && bound_count == 1 {
                    matches!(self.peek_at(i + 1).kind, TokenKind::Newline | TokenKind::Eof)
                } else {
                    true
                }
            }
            TokenKind::LBrace => {
                if had_parens && bound_count == 1 {
                    // Single parameterized item before `{`: treat as legacy bound only if
                    // capitalized (e.g. `PrimeOrderGroup(lambda) { ... }`), otherwise an
                    // inline shorthand method like `encrypt(x) { ... }`.
                    matches!(
                        &self.peek_at(1).kind,
                        TokenKind::Ident(s)
                            if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    )
                } else {
                    true
                }
            }
            _ => false,
        }
    }

    fn parse_scheme_kind_list(&mut self, out: &mut Vec<String>) {
        loop {
            if self.check(&TokenKind::Colon)
                || self.check(&TokenKind::LBrace)
                || self.at_line_end()
            {
                let tok = self.peek().clone();
                self.error_code_at(
                    "E_SCHEME_UNKNOWN_KIND",
                    tok.span,
                    format!("expected scheme kind name, found {}", tok.kind.describe()),
                    Some(format!(
                        "Valid scheme kinds are: {}, Aead.",
                        crate::keywords::SCHEME_KINDS.join(", ")
                    )),
                );
                break;
            }
            if !matches!(self.peek().kind, TokenKind::Ident(_)) {
                let tok = self.advance();
                self.error_code_at(
                    "E_SCHEME_UNKNOWN_KIND",
                    tok.span,
                    format!("expected scheme kind name, found {}", tok.kind.describe()),
                    Some(format!(
                        "Valid scheme kinds are: {}, Aead.",
                        crate::keywords::SCHEME_KINDS.join(", ")
                    )),
                );
                if self.eat(&TokenKind::Plus).is_none() {
                    break;
                }
                continue;
            }
            let kind_start = self.peek().span;
            let _ = self.parse_type();
            let kind_span = kind_start.merge(self.prev_span());
            let kind_text = self.slice_tokens_text(kind_start.start, kind_span.end);
            self.validate_scheme_kind(&kind_text, kind_span);
            out.push(kind_text);
            if self.eat(&TokenKind::Plus).is_none() {
                break;
            }
        }
    }

    fn validate_scheme_kind(&mut self, kind: &str, span: Span) {
        if crate::keywords::is_scheme_kind(kind) || kind.eq_ignore_ascii_case("aead") {
            return;
        }
        let valid_kinds = crate::keywords::SCHEME_KINDS.join(", ");
        let base_name = kind.split(['(', '.', '[']).next().unwrap_or(kind).trim();
        let hint = match closest_scheme_kind(base_name) {
            Some(best) => format!(
                "did you mean '{best}'? Valid scheme kinds are: {valid_kinds}, Aead."
            ),
            None => format!("Valid scheme kinds are: {valid_kinds}, Aead."),
        };
        self.error_code_at(
            "E_SCHEME_UNKNOWN_KIND",
            span,
            format!("unknown scheme kind '{kind}'"),
            Some(hint),
        );
    }

    fn parse_scheme_body(&mut self) -> Vec<Spanned<TopDecl>> {
        if self.eat(&TokenKind::LBrace).is_some() {
            let mut items = Vec::new();
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                while matches!(
                    self.peek().kind,
                    TokenKind::Newline | TokenKind::Semicolon | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                if self.check(&TokenKind::RBrace) || self.is_eof() {
                    break;
                }
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(member) = self.parse_scheme_member() {
                    items.push(member);
                    self.require_scheme_member_terminator(errs_before);
                } else {
                    while matches!(self.peek().kind, TokenKind::Semicolon | TokenKind::Newline) {
                        self.advance();
                    }
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return items;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return Vec::new();
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                return self.parse_indented_scheme_members();
            }
            return Vec::new();
        }

        let mut items = Vec::new();
        while !self.at_line_end() {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(member) = self.parse_scheme_member() {
                items.push(member);
            }
            if !self.finish_inline_scheme_member(errs_before) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        items
    }

    fn parse_indented_scheme_members(&mut self) -> Vec<Spanned<TopDecl>> {
        let mut items = Vec::new();
        while !self.check(&TokenKind::Dedent) && !self.is_eof() {
            self.skip_newlines();
            if self.check(&TokenKind::Dedent) || self.is_eof() {
                break;
            }
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(member) = self.parse_scheme_member() {
                items.push(member);
                self.require_scheme_member_terminator(errs_before);
            } else {
                self.eat_stmt_end();
            }
            if self.pos == before && !self.check(&TokenKind::Dedent) && !self.is_eof() {
                self.advance();
            }
        }
        self.eat(&TokenKind::Dedent);
        items
    }

    fn require_scheme_member_terminator(&mut self, errs_before: usize) {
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
            self.error_code_at(
                "E_SCHEME_INVALID_MEMBER",
                tok.span,
                format!(
                    "expected newline or ';' after scheme member, found {}",
                    tok.kind.describe()
                ),
                Some(
                    "Place each scheme member on its own line or separate members with ';'."
                        .to_string(),
                ),
            );
        }
        self.skip_invalid_scheme_member();
    }

    fn finish_inline_scheme_member(&mut self, errs_before: usize) -> bool {
        if self.eat(&TokenKind::Semicolon).is_some() {
            return true;
        }
        if self.at_line_end() {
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
            self.error_code_at(
                "E_SCHEME_INVALID_MEMBER",
                tok.span,
                format!(
                    "expected newline or ';' after scheme member, found {}",
                    tok.kind.describe()
                ),
                Some(
                    "Place each scheme member on its own line or separate members with ';'."
                        .to_string(),
                ),
            );
        }
        self.skip_invalid_scheme_member();
        false
    }

    fn looks_like_shorthand_scheme_method(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_))
            || !matches!(self.peek_at(1).kind, TokenKind::LParen)
        {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        return matches!(
                            self.peek_at(i).kind,
                            TokenKind::Arrow | TokenKind::Colon | TokenKind::LBrace
                        );
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_scheme_member(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if !attrs.is_empty() {
            self.skip_newlines();
            if self.check(&TokenKind::Dedent) || self.check(&TokenKind::RBrace) || self.is_eof() {
                let tok = self.peek().clone();
                self.error_code_at(
                    "E_SCHEME_INVALID_MEMBER",
                    tok.span,
                    format!(
                        "expected scheme member after attribute, found {}",
                        tok.kind.describe()
                    ),
                    Some(
                        "Scheme members must be `fn`, shorthand methods `name(...) -> T:`, aliases `name = expr`, `const`, `type`, `test`, or `property`."
                            .to_string(),
                    ),
                );
                return None;
            }
        }

        // `fn ...` -> TopDecl::Fn
        if matches!(self.peek().kind, TokenKind::Fn) {
            return self.parse_fn_decl(attrs, start);
        }

        // Shorthand `verify(...) -> Bool:` method head inside a `scheme` (Sig/MAC contract).
        if matches!(self.peek().kind, TokenKind::Verify)
            && matches!(self.peek_at(1).kind, TokenKind::LParen)
        {
            self.advance(); // 'verify'
            let params = self.parse_param_list();
            let ret = if self.eat(&TokenKind::Arrow).is_some() {
                Some(self.parse_type())
            } else {
                None
            };
            let body = self.parse_stmt_block();
            return Some(Spanned::new(
                TopDecl::Fn {
                    attrs,
                    name: "verify".to_string(),
                    params,
                    ret,
                    cost: None,
                    decreases: None,
                    body,
                },
                start.merge(self.prev_span()),
            ));
        }

        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            match kw.as_str() {
                "const"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_const_decl(start);
                }
                "type"
                    if (attrs.is_empty() || attrs.iter().all(is_file_allow_attr))
                        && self.is_ident_at(1) =>
                {
                    return self.parse_type_alias_decl(start);
                }
                "test" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_test_decl(attrs, start);
                }
                "property" if matches!(self.peek_at(1).kind, TokenKind::Str(_)) => {
                    return self.parse_property_decl(attrs, start);
                }
                _ => {}
            }

            // Shorthand method: `Ident '(' ParamList ')' ('->' Type)? (':' | '{') Block`
            if self.looks_like_shorthand_scheme_method() {
                let name = self.expect_ident("method name")?.node;
                let params = self.parse_param_list();
                let ret = if self.eat(&TokenKind::Arrow).is_some() {
                    Some(self.parse_type())
                } else {
                    None
                };
                let body = self.parse_stmt_block();
                return Some(Spanned::new(
                    TopDecl::Fn {
                        attrs,
                        name,
                        params,
                        ret,
                        cost: None,
                        decreases: None,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }

            // Alias / derived member: `Ident '=' Expr` (bare identifier LHS ONLY)
            if matches!(self.peek_at(1).kind, TokenKind::Eq) {
                let name = self.expect_ident("member name")?.node;
                self.advance(); // '='
                let value = self.parse_expr();
                return Some(Spanned::new(
                    TopDecl::SchemeAlias { attrs, name, value },
                    start.merge(self.prev_span()),
                ));
            }
        }

        let tok = self.peek().clone();
        self.error_code_at(
            "E_SCHEME_INVALID_MEMBER",
            tok.span,
            format!(
                "invalid scheme member starting with {}",
                tok.kind.describe()
            ),
            Some(
                "Allowed scheme members are `fn` declarations, shorthand methods `name(...) -> T: ...`, bare-identifier aliases `name = expr`, `const`, `type`, `test`, and `property`."
                    .to_string(),
            ),
        );
        self.skip_invalid_scheme_member();
        None
    }

    fn skip_invalid_scheme_member(&mut self) {
        if self.in_braced_block {
            let invalid_line = self.peek().span.line;
            while !self.is_eof() {
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                if self.check(&TokenKind::Semicolon) {
                    self.advance();
                    break;
                }
                if self.peek().span.line > invalid_line {
                    break;
                }
                if self.check(&TokenKind::LBrace) {
                    self.skip_balanced_braces();
                    if self.eat(&TokenKind::Semicolon).is_some() {
                        break;
                    }
                    break;
                }
                self.advance();
            }
            return;
        }

        if self.eat(&TokenKind::Indent).is_some() {
            let mut depth = 1usize;
            while depth > 0 && !self.is_eof() {
                match self.advance().kind {
                    TokenKind::Indent => depth += 1,
                    TokenKind::Dedent => depth -= 1,
                    _ => {}
                }
            }
            return;
        }

        while !self.is_eof() {
            match self.peek().kind {
                TokenKind::Dedent | TokenKind::RBrace => break,
                TokenKind::Semicolon => {
                    self.advance();
                    break;
                }
                TokenKind::Newline => {
                    self.advance();
                    if self.eat(&TokenKind::Indent).is_some() {
                        let mut depth = 1usize;
                        while depth > 0 && !self.is_eof() {
                            match self.advance().kind {
                                TokenKind::Indent => depth += 1,
                                TokenKind::Dedent => depth -= 1,
                                _ => {}
                            }
                        }
                    }
                    break;
                }
                TokenKind::LBrace => {
                    self.skip_balanced_braces();
                }
                _ => {
                    self.advance();
                }
            }
        }
    }

    fn parse_impl_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'impl'
        let path = self.parse_dot_path();
        let for_ty = if self.eat(&TokenKind::For).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let where_clause = if self.eat_kw("where").is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_top_decl_block();
        Some(Spanned::new(
            TopDecl::Impl {
                attrs,
                path,
                for_ty,
                where_clause,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_stub_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'stub'
        let name = self.expect_ident("stub name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ty = if self.check(&TokenKind::Colon) && !matches!(self.peek_at(1).kind, TokenKind::Newline) {
            self.advance();
            Some(self.parse_type())
        } else {
            None
        };
        let as_ideal = if self.eat_kw("as").is_some() {
            let expr = self.parse_expr();
            Some(Spanned::new(
                StubIdealModel::from_expr(&expr.node),
                expr.span,
            ))
        } else {
            None
        };
        let mut constraints = StubConstraints::default();
        let mut body = Vec::new();
        if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_stub_block(&mut constraints, &mut body);
        }
        Some(Spanned::new(
            TopDecl::Stub {
                attrs,
                name,
                params,
                ty,
                as_ideal,
                constraints,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_stub_block(
        &mut self,
        constraints: &mut StubConstraints,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            self.skip_layout();
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                self.parse_stub_entry(constraints, body);
                while matches!(
                    self.peek().kind,
                    TokenKind::Semicolon | TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
                ) {
                    self.advance();
                }
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return;
        }

        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    self.parse_stub_entry(constraints, body);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() {
                let before = self.pos;
                self.parse_stub_entry(constraints, body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }

    fn parse_stub_entry(
        &mut self,
        constraints: &mut StubConstraints,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        // `law <name>(args...): <expr>` (or `law <name>: <expr>`)
        if self.check_kw("law") && self.is_ident_at(1) {
            let law_start = self.advance().span;
            let Some(name_tok) = self.expect_ident("law name") else {
                return;
            };
            let params = if self.check(&TokenKind::LParen) {
                self.parse_param_list()
            } else {
                Vec::new()
            };
            self.expect(TokenKind::Colon, "':' after law header");
            let expr = self.parse_expr();
            let span = law_start.merge(expr.span);
            constraints.laws.push(StubLaw {
                name: name_tok.node,
                params,
                expr,
                span,
            });
            return;
        }

        // Constraint clauses: `properties:`, `view:`, `forbid:`, `threat:`, `min_bits:`
        if let TokenKind::Ident(kw) = self.peek().kind.clone() {
            if matches!(self.peek_at(1).kind, TokenKind::Colon) {
                match kw.as_str() {
                    "properties" => {
                        self.advance();
                        self.advance();
                        constraints.properties.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "view" => {
                        self.advance();
                        self.advance();
                        constraints.view.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "forbid" => {
                        self.advance();
                        self.advance();
                        constraints.forbid.extend(self.parse_stub_tag_list());
                        return;
                    }
                    "threat" => {
                        self.advance();
                        self.advance();
                        let t_start = self.peek().span;
                        let text = self.consume_stub_threat_text();
                        let t_span = t_start.merge(self.prev_span());
                        constraints.threat = Some(Spanned::new(text, t_span));
                        return;
                    }
                    "min_bits" => {
                        self.advance();
                        self.advance();
                        let mb = self.parse_stub_min_bits();
                        constraints.min_bits = Some(mb);
                        return;
                    }
                    _ => {}
                }
            }
        }

        if let Some(stmt) = self.parse_stmt() {
            body.push(stmt);
        }
    }

    fn parse_stub_tag_list(&mut self) -> Vec<Spanned<String>> {
        let mut tags = Vec::new();
        if self.eat(&TokenKind::LBracket).is_some() {
            while !self.check(&TokenKind::RBracket) && !self.is_eof() {
                self.skip_layout();
                if self.check(&TokenKind::RBracket) {
                    break;
                }
                if let Some(tag) = self.parse_stub_tag_item() {
                    tags.push(tag);
                } else {
                    let tok = self.advance();
                    self.error_at(
                        tok.span,
                        format!("expected capability tag, found {}", tok.kind.describe()),
                        None,
                    );
                    break;
                }
                self.skip_layout();
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RBracket, "']'");
        } else if let Some(tag) = self.parse_stub_tag_item() {
            tags.push(tag);
        }
        tags
    }

    fn parse_stub_tag_item(&mut self) -> Option<Spanned<String>> {
        match self.peek().kind.clone() {
            TokenKind::Str(s) => {
                let tok = self.advance();
                Some(Spanned::new(s, tok.span))
            }
            _ => {
                let first = self.eat_field_name()?;
                let mut text = first.node;
                let mut span = first.span;
                while self.eat(&TokenKind::Dot).is_some() {
                    if let Some(seg) = self.eat_field_name() {
                        text.push('.');
                        text.push_str(&seg.node);
                        span = span.merge(seg.span);
                    } else {
                        break;
                    }
                }
                Some(Spanned::new(text, span))
            }
        }
    }

    fn parse_stub_min_bits(&mut self) -> StubMinBits {
        let mut mb = StubMinBits::default();
        // Single integer shorthand: `min_bits: 128`
        if let TokenKind::Int { raw, .. } = self.peek().kind.clone() {
            let tok = self.advance();
            match raw.replace('_', "").parse::<u16>() {
                Ok(v) => mb.classical = Some(v),
                Err(_) => self.error_at(tok.span, format!("invalid min_bits integer '{raw}'"), None),
            }
            return mb;
        }
        // Labeled form: `min_bits: classical 128, quantum 128` (optional `:` after label)
        loop {
            if self.at_line_end() {
                break;
            }
            let Some(label) = self.expect_ident("'classical' or 'quantum'") else {
                break;
            };
            self.eat(&TokenKind::Colon);
            match self.peek().kind.clone() {
                TokenKind::Int { raw, .. } => {
                    let tok = self.advance();
                    let val = match raw.replace('_', "").parse::<u16>() {
                        Ok(v) => v,
                        Err(_) => {
                            self.error_at(tok.span, format!("invalid bit strength '{raw}'"), None);
                            0
                        }
                    };
                    match label.node.as_str() {
                        "classical" => mb.classical = Some(val),
                        "quantum" | "pq" => mb.quantum = Some(val),
                        other => self.error_at(
                            label.span,
                            format!("unknown min_bits qualifier '{other}'"),
                            Some("expected 'classical' or 'quantum'".to_string()),
                        ),
                    }
                }
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected integer bit strength after '{}', found {}", label.node, tok.kind.describe()),
                        None,
                    );
                    break;
                }
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        mb
    }

    fn is_stub_clause_start(&self) -> bool {
        if self.check_kw("law") && self.is_ident_at(1) {
            return true;
        }
        if let TokenKind::Ident(kw) = &self.peek().kind {
            if matches!(self.peek_at(1).kind, TokenKind::Colon)
                && matches!(
                    kw.as_str(),
                    "properties" | "view" | "forbid" | "threat" | "min_bits"
                )
            {
                return true;
            }
        }
        false
    }

    fn consume_stub_threat_text(&mut self) -> String {
        let start_byte = self.peek().span.start;
        let mut end_byte = start_byte;
        let mut paren_depth: usize = 0;
        while !self.at_line_end() {
            if paren_depth == 0 {
                if self.check(&TokenKind::LBrace) || self.is_stub_clause_start() {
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

    fn parse_oracle_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'oracle'
        let name = self.expect_ident("oracle name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ty = if self.check(&TokenKind::Colon) && !matches!(self.peek_at(1).kind, TokenKind::Newline) {
            self.advance();
            Some(self.parse_type())
        } else {
            None
        };
        let body = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_stmt_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Oracle {
                attrs,
                name,
                params,
                ty,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_assumption_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'assumption'
        let name = self.expect_ident("assumption name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let mut body = Vec::new();
        let mut games = Vec::new();
        if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_assumption_body(&mut body, &mut games);
        }
        Some(Spanned::new(
            TopDecl::Assumption {
                attrs,
                name,
                params,
                body,
                games,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_assumption_body(
        &mut self,
        body: &mut Vec<Spanned<Stmt>>,
        games: &mut Vec<Spanned<TopDecl>>,
    ) {
        let parse_one = |p: &mut Parser<'_>,
                         body: &mut Vec<Spanned<Stmt>>,
                         games: &mut Vec<Spanned<TopDecl>>| {
            let item_start = p.peek().span;
            if p.check_kw("game") && p.is_ident_at(1) {
                if let Some(g) = p.parse_game_decl(Vec::new(), item_start) {
                    games.push(g);
                }
                return;
            }
            if let Some(s) = p.parse_stmt() {
                body.push(s);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_one(self, body, games);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return;
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_one(self, body, games);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() {
                let before = self.pos;
                parse_one(self, body, games);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }

    fn parse_reduction_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'reduction'
        let name = self.expect_ident("reduction name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let assumption = if self.eat(&TokenKind::For).is_some() {
            Some(self.parse_expr())
        } else {
            self.error_at(
                start.merge(self.prev_span()),
                format!("reduction `{name}` requires a `for <Assumption>` clause"),
                Some(format!("Write `reduction {name}(...) for <Assumption>:`")),
            );
            None
        };
        let (body, methods) = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_reduction_body()
        } else {
            (Vec::new(), Vec::new())
        };
        Some(Spanned::new(
            TopDecl::Reduction {
                attrs,
                name,
                params,
                assumption,
                body,
                methods,
            },
            start.merge(self.prev_span()),
        ))
    }

    /// Parses either a classic flat statement body (`reduction Red(ch) for DDH(G): ...`)
    /// or a Spec 15 method-style body (`reduction R(A) for DDH(G): distinguish(X, Y, Z): ...`).
    fn parse_reduction_body(&mut self) -> (Vec<Spanned<Stmt>>, Vec<Spanned<TopDecl>>) {
        let looks_like_method_body = {
            let offset = if self.check(&TokenKind::Colon) {
                if matches!(self.peek_at(1).kind, TokenKind::Newline)
                    && matches!(self.peek_at(2).kind, TokenKind::Indent)
                {
                    3
                } else {
                    1
                }
            } else {
                // `{`
                1
            };
            self.looks_like_reduction_method_at(offset)
        };

        if !looks_like_method_body {
            return (self.parse_stmt_block(), Vec::new());
        }

        let mut methods = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                if let Some(m) = self.parse_reduction_method() {
                    methods.push(m);
                }
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return (Vec::new(), methods);
        }

        self.eat(&TokenKind::Colon);
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                if let Some(m) = self.parse_reduction_method() {
                    methods.push(m);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else if !self.at_line_end() {
            if let Some(m) = self.parse_reduction_method() {
                methods.push(m);
            }
        }
        (Vec::new(), methods)
    }

    fn looks_like_reduction_method_at(&self, mut idx: usize) -> bool {
        while matches!(self.peek_at(idx).kind, TokenKind::At) {
            idx += 1;
            if matches!(self.peek_at(idx).kind, TokenKind::Ident(_)) {
                idx += 1;
            }
            if matches!(self.peek_at(idx).kind, TokenKind::LParen) {
                let mut depth = 1usize;
                idx += 1;
                while depth > 0 && !matches!(self.peek_at(idx).kind, TokenKind::Eof) {
                    match self.peek_at(idx).kind {
                        TokenKind::LParen => depth += 1,
                        TokenKind::RParen => depth -= 1,
                        _ => {}
                    }
                    idx += 1;
                }
            }
            while matches!(self.peek_at(idx).kind, TokenKind::Newline) {
                idx += 1;
            }
        }
        if matches!(self.peek_at(idx).kind, TokenKind::Fn) {
            return true;
        }
        if !matches!(self.peek_at(idx).kind, TokenKind::Ident(_)) {
            return false;
        }
        if !matches!(self.peek_at(idx + 1).kind, TokenKind::LParen) {
            return false;
        }
        let mut depth = 1usize;
        let mut j = idx + 2;
        while depth > 0 && !matches!(self.peek_at(j).kind, TokenKind::Eof) {
            match self.peek_at(j).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => depth -= 1,
                _ => {}
            }
            j += 1;
        }
        if depth != 0 {
            return false;
        }
        matches!(
            self.peek_at(j).kind,
            TokenKind::Colon | TokenKind::LBrace | TokenKind::Arrow
        )
    }

    fn parse_reduction_method(&mut self) -> Option<Spanned<TopDecl>> {
        let start = self.peek().span;
        let attrs = self.parse_leading_attrs();
        if self.check(&TokenKind::Fn) {
            return self.parse_fn_decl(attrs, start);
        }
        let name = self.expect_ident("reduction method name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        let body = if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            self.parse_stmt_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                cost: None,
                decreases: None,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_functionality_decl(
        &mut self,
        attrs: Vec<Attr>,
        start: Span,
    ) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'functionality'
        let name = self.expect_ident("functionality name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };

        let mut parties = Vec::new();
        let mut state = Vec::new();
        let mut leakage = Vec::new();
        let mut body = Vec::new();
        let prev_cohorts = std::mem::take(&mut self.pending_cohorts);

        let parse_item = |p: &mut Parser<'_>,
                          parties: &mut Vec<String>,
                          state: &mut Vec<(String, Spanned<Expr>)>,
                          leakage: &mut Vec<(String, Option<TypeExpr>)>,
                          body: &mut Vec<Spanned<ProtoStmt>>| {
            if p.check_kw("parties") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                p.parse_party_ident_list(parties);
            } else if p.check_kw("state") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let state_start = p.peek().span;
                p.advance();
                p.advance();
                state.extend(p.parse_non_empty_state_block(state_start));
            } else if p.check_kw("leakage") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                while !p.at_line_end() {
                    if let Some(id) = p.expect_ident("leakage name") {
                        let ty = if p.eat(&TokenKind::Colon).is_some() {
                            Some(p.parse_type())
                        } else {
                            None
                        };
                        leakage.push((id.node, ty));
                    } else {
                        break;
                    }
                    if p.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
            } else if let Some(ps) = p.parse_proto_stmt() {
                if let ProtoStmt::OnHandler { trigger, .. } = &ps.node {
                    if matches!(
                        trigger.as_str(),
                        "input" | "recv" | "corrupt" | "heal" | "query" | "corrupt_msg" | "leakage"
                    ) {
                        body.push(ps);
                    } else {
                        p.error_at(
                            ps.span,
                            format!("unsupported handler trigger `{trigger}` in functionality body"),
                            Some("Use `on input`, `on recv`, `on query`, `on corrupt`, or `on heal`.".to_string()),
                        );
                    }
                } else {
                    p.error_at(
                        ps.span,
                        "unexpected statement or party block in functionality body".to_string(),
                        Some("Functionalities support `parties:`, `state:`, `leakage:`, `cohort`, and `on input`/`on recv` handlers; check clause spelling.".to_string()),
                    );
                }
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_item(self, &mut parties, &mut state, &mut leakage, &mut body);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_item(self, &mut parties, &mut state, &mut leakage, &mut body);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }

        let cohorts = std::mem::replace(&mut self.pending_cohorts, prev_cohorts);
        Some(Spanned::new(
            TopDecl::Functionality {
                attrs,
                name,
                params,
                parties,
                state,
                leakage,
                body,
                cohorts,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_protocol_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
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

        while self.is_proto_header_at(0) {
            let clause_span = self.peek().span;
            let kw = match &self.peek().kind {
                TokenKind::Ident(s) => s.clone(),
                _ => break,
            };
            self.advance();
            if !seen_clauses.insert(kw.clone()) {
                self.error_at(
                    clause_span,
                    format!("duplicate `{kw}` clause in protocol '{name}' header"),
                    Some("Declare each protocol header clause at most once; combine comma-separated lists instead.".to_string()),
                );
            }
            match kw.as_str() {
                "parties" => {
                    self.eat(&TokenKind::Colon);
                    self.parse_party_ident_list(&mut parties);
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
                        realizes = Some(self.parse_expr());
                    }
                }
                "requires" => loop {
                    requires.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "assuming" => loop {
                    assuming.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "threat" => {
                    self.eat(&TokenKind::Colon);
                    threat = Some(self.consume_threat_text());
                }
                "oracles" => loop {
                    if let Some(oname) = self.expect_ident("oracle name") {
                        self.expect(TokenKind::Colon, "':'");
                        let expr = self.parse_expr();
                        oracles.push((oname.node, expr));
                    } else {
                        break;
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "channels" => {
                    let text = self.consume_line_text();
                    let span = clause_span.merge(self.prev_span());
                    channels.push(Spanned::new(text, span));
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

    fn parse_party_ident_list(&mut self, parties: &mut Vec<String>) {
        let bracketed = self.eat(&TokenKind::LBracket).is_some();
        while !self.is_eof() {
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
        if self.try_parse_inline_parties(parties, seen_clauses) {
            return true;
        }
        if self.try_parse_inline_threat(threat, seen_clauses) {
            return true;
        }
        if self.check_kw("threat")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'threat'
            if !seen_clauses.insert("threat".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `threat` clause in protocol".to_string(),
                    Some("Declare `threat` at most once per protocol.".to_string()),
                );
            }
            *threat = Some(self.consume_threat_text());
            return true;
        }
        if self.check_kw("realizes")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'realizes'
            if !seen_clauses.insert("realizes".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `realizes` clause in protocol".to_string(),
                    Some("Declare `realizes` at most once per protocol.".to_string()),
                );
            }
            *realizes = Some(self.parse_expr());
            return true;
        }
        if self.check_kw("requires")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'requires'
            if !seen_clauses.insert("requires".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `requires` clause in protocol".to_string(),
                    Some("Combine comma-separated items in a single `requires` clause.".to_string()),
                );
            }
            loop {
                requires.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            return true;
        }
        if self.check_kw("assuming")
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket | TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'assuming'
            if !seen_clauses.insert("assuming".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `assuming` clause in protocol".to_string(),
                    Some("Combine comma-separated items in a single `assuming` clause.".to_string()),
                );
            }
            loop {
                assuming.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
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
            && !matches!(
                self.peek_at(2).kind,
                TokenKind::Newline | TokenKind::LBrace | TokenKind::Eof | TokenKind::Dedent
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'parties'
            self.advance(); // ':'
            if !seen_clauses.insert("parties".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `parties` clause in protocol".to_string(),
                    Some("Declare `parties:` at most once per protocol.".to_string()),
                );
            }
            self.parse_party_ident_list(parties);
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
            && !matches!(
                self.peek_at(2).kind,
                TokenKind::Newline | TokenKind::LBrace | TokenKind::Eof | TokenKind::Dedent
            )
        {
            let clause_span = self.peek().span;
            self.advance(); // 'threat'
            self.advance(); // ':'
            if !seen_clauses.insert("threat".to_string()) {
                self.error_at(
                    clause_span,
                    "duplicate `threat` clause in protocol".to_string(),
                    Some("Declare `threat:` at most once per protocol.".to_string()),
                );
            }
            *threat = Some(self.consume_threat_text());
            return true;
        }
        false
    }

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

    fn parse_proto_stmt(&mut self) -> Option<Spanned<ProtoStmt>> {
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
                self.advance(); // int
                let round_num = parse_int_u64(&raw, radix).unwrap_or(0);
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
            if self.is_ident_at(1) {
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
                self.sync_to_next_stmt();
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
        let sp = stmt.span;
        Some(Spanned::new(ProtoStmt::Stmt(stmt.node), sp))
    }

    /// Parses a party action block after `Party:`. Supports:
    /// - `L:\n  stmt1\n  stmt2`
    /// - `L: stmt1; stmt2`
    /// - `L: stmt1\n   stmt2` (continuation indented under `stmt1`)
    /// - `L: { stmt1; stmt2 }`
    fn parse_party_block_after_colon(&mut self) -> Vec<Spanned<Stmt>> {
        self.expect(TokenKind::Colon, "':'");
        if self.check(&TokenKind::LBrace) {
            return self.parse_braced_stmt_block();
        }
        let mut stmts = Vec::new();
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(s) = self.parse_stmt() {
                        stmts.push(s);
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
            return stmts;
        }
        // Inline first line statements separated by `;`.
        while !self.at_line_end() {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(s) = self.parse_stmt() {
                stmts.push(s);
            }
            if !self.finish_inline_stmt(errs_before, false) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        // Optional indented continuation lines aligned under the first statement.
        if matches!(self.peek().kind, TokenKind::Newline)
            && matches!(self.peek_at(1).kind, TokenKind::Indent)
        {
            self.advance(); // Newline
            self.advance(); // Indent
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(s) = self.parse_stmt() {
                    stmts.push(s);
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
        stmts
    }

    fn try_parse_on_handler(
        &mut self,
    ) -> Option<(String, Vec<Spanned<Expr>>, Option<Spanned<Expr>>, Vec<Spanned<Stmt>>)> {
        // Only treat `on` as handler if followed by trigger name (`Ident` or `recv`) and `(` or ident.
        let next_is_trigger = matches!(
            self.peek_at(1).kind,
            TokenKind::Ident(_) | TokenKind::Recv
        );
        if !next_is_trigger {
            return None;
        }
        self.advance(); // 'on'
        let trigger_tok = self.advance();
        let trigger_span = trigger_tok.span;
        let trigger = match trigger_tok.kind {
            TokenKind::Ident(s) => s,
            TokenKind::Recv => "recv".to_string(),
            _ => unreachable!(),
        };
        const VALID_HANDLER_TRIGGERS: &[&str] = &[
            "input",
            "recv",
            "corrupt",
            "heal",
            "query",
            "corrupt_msg",
            "leakage",
        ];
        if !VALID_HANDLER_TRIGGERS.contains(&trigger.as_str()) {
            self.error_at(
                trigger_span,
                format!(
                    "unknown handler trigger `{trigger}` (expected one of: {})",
                    VALID_HANDLER_TRIGGERS.join(", ")
                ),
                Some("Use a supported `on <trigger>(...)` handler trigger.".to_string()),
            );
        }
        // Support `on query H(r, C_r):` as well as `on input(S, InitSet(Y)):`
        let mut args = Vec::new();
        if self.check_ident_or_lparen_on_trigger() {
            if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::LParen) {
                let callee_tok = self.advance();
                let callee_name = match callee_tok.kind {
                    TokenKind::Ident(s) => s,
                    _ => unreachable!(),
                };
                self.advance(); // '('
                let (_, inner_args) = self.parse_call_args_inner();
                let end = self
                    .expect(TokenKind::RParen, "')'")
                    .map(|t| t.span)
                    .unwrap_or_else(|| self.prev_span());
                let call = Expr::Call {
                    callee: Box::new(Spanned::new(Expr::Ident(callee_name), callee_tok.span)),
                    using: Vec::new(),
                    args: inner_args,
                };
                args.push(Spanned::new(call, callee_tok.span.merge(end)));
            } else if self.eat(&TokenKind::LParen).is_some() {
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    args.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
            }
        }
        let guard = if self.eat_kw("when").is_some() || self.eat(&TokenKind::If).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let errs_before = self.errors.len();
        let body = self.parse_stmt_block();
        if body.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                trigger_span.merge(self.prev_span()),
                format!("`on {trigger}` handler body cannot be empty"),
                Some(format!("Add at least one statement inside the `on {trigger}` handler body.")),
            );
        }
        Some((trigger, args, guard, body))
    }

    /// Contextually parses `cohort <Name>(<size> [, threshold: <thresh>])`
    /// or `cohort <Name>(size: <size>, threshold: <thresh>)` or `cohort <Name>[<size>]`
    /// into a dedicated [`CohortDecl`] AST node.
    /// Leaves `cohort` usable as a normal variable/parameter identifier everywhere else.
    fn try_parse_cohort_decl(&mut self, start: Span) -> Option<Spanned<CohortDecl>> {
        if !self.check_kw("cohort")
            || !self.is_ident_at(1)
            || !matches!(self.peek_at(2).kind, TokenKind::LParen | TokenKind::LBracket)
        {
            return None;
        }
        self.advance(); // 'cohort'
        let name_tok = self.expect_ident("cohort name")?;
        let name = name_tok.node;

        let is_bracket = self.eat(&TokenKind::LBracket).is_some();
        if !is_bracket {
            self.expect(TokenKind::LParen, "'('");
        }
        let close_tok = if is_bracket {
            TokenKind::RBracket
        } else {
            TokenKind::RParen
        };
        let close_desc = if is_bracket { "']'" } else { "')'" };

        let mut size_expr: Option<Spanned<Expr>> = None;
        let mut threshold_expr: Option<Spanned<Expr>> = None;

        while !self.check(&close_tok) && !self.is_eof() {
            if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::Colon) {
                let label = match self.advance().kind {
                    TokenKind::Ident(s) => s,
                    _ => unreachable!(),
                };
                self.advance(); // ':'
                let val = self.parse_expr();
                match label.as_str() {
                    "size" | "n" => size_expr = Some(val),
                    "threshold" | "t" => threshold_expr = Some(val),
                    other => {
                        self.error_at(
                            val.span,
                            format!("unknown cohort parameter '{other}'"),
                            Some("expected 'size:' or 'threshold:'".to_string()),
                        );
                    }
                }
            } else {
                let val = self.parse_expr();
                if size_expr.is_none() {
                    size_expr = Some(val);
                } else if threshold_expr.is_none() {
                    threshold_expr = Some(val);
                } else {
                    self.error_at(
                        val.span,
                        "unexpected extra argument in cohort declaration".to_string(),
                        Some("cohort takes size and optional threshold".to_string()),
                    );
                }
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(close_tok, close_desc);

        let size = match size_expr {
            Some(s) => s,
            None => {
                let sp = self.prev_span();
                self.error_at(
                    sp,
                    "cohort declaration requires a size expression".to_string(),
                    Some("e.g., cohort Validators(n, threshold: t) or cohort Committee[5]".to_string()),
                );
                Spanned::new(Expr::Int(0), sp)
            }
        };

        Some(Spanned::new(
            CohortDecl {
                name,
                size,
                threshold: threshold_expr,
            },
            start.merge(self.prev_span()),
        ))
    }

    /// Contextually parses `on_heal(<party_args>) [if <guard> | when <guard>]: <body>`
    /// (and parameterless `on_heal [if <guard>]: <body>`), leaving `on_heal` usable
    /// as a normal variable, parameter, or call identifier everywhere else.
    fn try_parse_on_heal_handler(
        &mut self,
    ) -> Option<(Vec<Spanned<Expr>>, Option<Spanned<Expr>>, Vec<Spanned<Stmt>>)> {
        if !self.check_kw("on_heal") {
            return None;
        }
        // Look ahead past optional `(...)` to verify this is a handler header (`:`, `{`, `if`, `when`),
        // NOT a normal function call `on_heal(x)` or assignment `on_heal = ...`.
        let after_args = if matches!(self.peek_at(1).kind, TokenKind::LParen) {
            let mut offset = 2usize;
            let mut depth = 1usize;
            while depth > 0 {
                match self.peek_at(offset).kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    TokenKind::Eof => return None,
                    _ => {}
                }
                offset += 1;
            }
            offset
        } else {
            1
        };
        let is_handler_suffix = matches!(
            &self.peek_at(after_args).kind,
            TokenKind::Colon | TokenKind::LBrace | TokenKind::If
        ) || matches!(&self.peek_at(after_args).kind, TokenKind::Ident(s) if s == "when");
        if !is_handler_suffix {
            return None;
        }

        self.advance(); // 'on_heal'
        let mut args = Vec::new();
        if self.eat(&TokenKind::LParen).is_some() {
            while !self.check(&TokenKind::RParen) && !self.is_eof() {
                args.push(self.parse_expr());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen, "')'");
        }
        let guard = if self.eat_kw("when").is_some() || self.eat(&TokenKind::If).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some((args, guard, body))
    }

    fn check_ident_or_lparen_on_trigger(&self) -> bool {
        self.check(&TokenKind::LParen)
            || (self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::LParen))
    }

    fn parse_non_empty_state_block(&mut self, start: Span) -> Vec<(String, Spanned<Expr>)> {
        let errs_before = self.errors.len();
        let inits = self.parse_field_init_list();
        if inits.is_empty() && self.errors.len() == errs_before {
            self.error_at(
                start.merge(self.prev_span()),
                "`state:` block cannot be empty".to_string(),
                Some(
                    "Declare at least one state field initialization (e.g. `state: x = 0`)."
                        .to_string(),
                ),
            );
        }
        inits
    }

    fn parse_field_init_list(&mut self) -> Vec<(String, Spanned<Expr>)> {
        let mut out = Vec::new();
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    if let Some(k) = self.expect_ident("state field name") {
                        self.expect(TokenKind::Eq, "'='");
                        let v = self.parse_expr();
                        out.push((k.node, v));
                    } else {
                        self.sync_to_next_stmt();
                    }
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                }
                self.eat(&TokenKind::Dedent);
            }
            return out;
        }
        while !self.at_line_end() {
            if let Some(k) = self.expect_ident("state field name") {
                self.expect(TokenKind::Eq, "'='");
                let v = self.parse_expr();
                out.push((k.node, v));
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        out
    }

    fn parse_zk_tx_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'zk_tx' or 'contract'
        let name = self.expect_ident("zk_tx/contract name")?.node;
        let public_params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };

        let mut private_params = Vec::new();
        let mut state = Vec::new();
        let mut requires = Vec::new();

        let parse_section = |p: &mut Parser<'_>,
                             private_params: &mut Vec<Param>,
                             state: &mut Vec<(String, Spanned<Expr>)>,
                             requires: &mut Vec<Spanned<Stmt>>| {
            if p.check_kw("private") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.check(&TokenKind::LParen) {
                    private_params.extend(p.parse_param_list());
                } else {
                    private_params.extend(p.parse_unparen_param_list());
                }
            } else if p.check_kw("state") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let state_start = p.peek().span;
                p.advance();
                p.advance();
                state.extend(p.parse_non_empty_state_block(state_start));
            } else if p.check_kw("require")
                && matches!(p.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace)
            {
                p.advance();
                let req_stmts = p.parse_stmt_block();
                for stmt in req_stmts {
                    match stmt.node {
                        Stmt::Expr(_) => requires.push(stmt),
                        _ => p.error_at(
                            stmt.span,
                            format!(
                                "zk_tx `{name}` `require` accepts only Bool predicate expressions (no statements)"
                            ),
                            Some("Write a single Bool expression per constraint, e.g. `x == 1`.".to_string()),
                        ),
                    }
                }
            } else if let Some(s) = p.parse_stmt() {
                requires.push(s);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_section(self, &mut private_params, &mut state, &mut requires);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
        } else {
            self.eat(&TokenKind::Colon);
            self.eat(&TokenKind::Newline);
            let indented = self.eat(&TokenKind::Indent).is_some();
            if indented {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_section(self, &mut private_params, &mut state, &mut requires);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            } else {
                while self.check_kw("private")
                    || self.check_kw("state")
                    || self.check_kw("require")
                {
                    let before = self.pos;
                    parse_section(self, &mut private_params, &mut state, &mut requires);
                    self.eat_stmt_end();
                    if self.pos == before {
                        break;
                    }
                }
            }
        }

        Some(Spanned::new(
            TopDecl::ZkTx {
                attrs,
                name,
                public_params,
                private_params,
                state,
                requires,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_game_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'game'
        let name = self.expect_ident("game name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        if self.eat(&TokenKind::Arrow).is_some() {
            let _ = self.parse_type();
        }
        let mut base = None;
        let mut patches = Vec::new();
        let mut body = Vec::new();
        if self.eat(&TokenKind::Eq).is_some() {
            let prev_with = self.stop_before_by;
            let _ = prev_with;
            base = Some(self.parse_game_base_expr());
            if self.eat_kw("with").is_some() {
                patches = self.parse_game_patch_block();
            }
        } else {
            self.parse_game_body(&mut patches, &mut body);
        }
        Some(Spanned::new(
            TopDecl::Game {
                attrs,
                name,
                params,
                base,
                patches,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_game_body(
        &mut self,
        patches: &mut Vec<Spanned<GamePatch>>,
        body: &mut Vec<Spanned<Stmt>>,
    ) {
        let parse_one = |p: &mut Parser<'_>,
                         patches: &mut Vec<Spanned<GamePatch>>,
                         body: &mut Vec<Spanned<Stmt>>| {
            let start = p.peek().span;
            if p.check_kw("on_heal") {
                if let Some((args, guard, hbody)) = p.try_parse_on_heal_handler() {
                    patches.push(Spanned::new(
                        GamePatch::OnHandler {
                            trigger: "heal".to_string(),
                            args,
                            guard,
                            body: hbody,
                        },
                        start.merge(p.prev_span()),
                    ));
                    return;
                }
            }
            if p.check_kw("on") {
                if let Some((trigger, args, guard, hbody)) = p.try_parse_on_handler() {
                    patches.push(Spanned::new(
                        GamePatch::OnHandler {
                            trigger,
                            args,
                            guard,
                            body: hbody,
                        },
                        start.merge(p.prev_span()),
                    ));
                    return;
                }
            }
            if let Some(s) = p.parse_stmt() {
                body.push(s);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_one(self, patches, body);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return;
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_one(self, patches, body);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        } else {
            while !self.at_line_end() {
                let before = self.pos;
                parse_one(self, patches, body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
    }

    fn parse_game_base_expr(&mut self) -> Spanned<Expr> {
        self.parse_expr()
    }

    fn parse_game_patch_block(&mut self) -> Vec<Spanned<GamePatch>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                while self.eat(&TokenKind::Semicolon).is_some() {}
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
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else {
            while !self.at_line_end() {
                if let Some(p) = self.parse_game_patch_item() {
                    items.push(p);
                }
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
            }
        }
        items
    }

    fn parse_game_patch_item(&mut self) -> Option<Spanned<GamePatch>> {
        let start = self.peek().span;
        if self.check_kw("replace") {
            self.advance();
            let prev = self.stop_before_by;
            self.stop_before_by = true;
            let target = self.parse_expr();
            self.stop_before_by = prev;
            self.eat_kw("by");
            let replacement = self.parse_expr();
            return Some(Spanned::new(
                GamePatch::Replace {
                    target,
                    replacement,
                },
                start.merge(self.prev_span()),
            ));
        }
        if self.check_kw("on_heal") {
            if let Some((args, guard, body)) = self.try_parse_on_heal_handler() {
                return Some(Spanned::new(
                    GamePatch::OnHandler {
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
                    GamePatch::OnHandler {
                        trigger,
                        args,
                        guard,
                        body,
                    },
                    start.merge(self.prev_span()),
                ));
            }
        }
        let stmt = self.parse_stmt()?;
        let sp = stmt.span;
        Some(Spanned::new(GamePatch::Stmt(stmt.node), sp))
    }

    fn parse_simulator_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'simulator'
        let name = self.expect_ident("simulator name")?.node;
        self.expect(TokenKind::For, "'for'");
        let for_proto = self.parse_expr();
        if !self.check_kw("realizing") {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!("expected 'realizing', found {}", tok.kind.describe()),
                None,
            );
        } else {
            self.advance();
        }
        let realizing = self.parse_expr();
        let mut synthesize = false;
        let mut body = Vec::new();
        if self.eat_kw("by").is_some() {
            if self.eat_kw("synthesize").is_some() {
                synthesize = true;
                if self.eat(&TokenKind::LParen).is_some() {
                    let _ = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                }
            }
        } else if self.check(&TokenKind::Colon) || self.check(&TokenKind::LBrace) {
            body = self.parse_stmt_block();
        }
        Some(Spanned::new(
            TopDecl::Simulator {
                attrs,
                name,
                for_proto,
                realizing,
                synthesize,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_scenario_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'scenario'
        let name = match self.expect(TokenKind::Str(String::new()), "scenario name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        self.expect(TokenKind::For, "'for'");
        let target = self.parse_expr();
        let mut seed = None;
        for inline_attr in self.parse_inline_bracket_attrs() {
            if inline_attr.name == "seed" {
                let parsed_seed = inline_attr.args.first().and_then(|arg| match arg.value.node {
                    Expr::Int(v) if v >= 0 => Some(v as u64),
                    Expr::BigInt(ref s) => {
                        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                            u64::from_str_radix(hex, 16).ok()
                        } else {
                            s.parse::<u64>().ok()
                        }
                    }
                    _ => None,
                });
                if let Some(v) = parsed_seed {
                    seed = Some(v);
                } else {
                    attrs.push(inline_attr);
                }
            } else {
                attrs.push(inline_attr);
            }
        }

        let mut inputs = Vec::new();
        let mut parties = Vec::new();
        let mut attacks = Vec::new();
        let mut steps = Vec::new();
        let mut expects = Vec::new();

        let parse_item = |p: &mut Parser<'_>,
                          inputs: &mut Vec<Spanned<InputBind>>,
                          parties: &mut Vec<String>,
                          attacks: &mut Vec<Spanned<AttackBlock>>,
                          steps: &mut Vec<Spanned<Stmt>>,
                          expects: &mut Vec<Spanned<Expr>>| {
            if p.check_kw("inputs") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.eat(&TokenKind::Newline).is_some() && p.eat(&TokenKind::Indent).is_some() {
                    while !p.check(&TokenKind::Dedent) && !p.is_eof() {
                        let before = p.pos;
                        if let Some(bind) = p.parse_input_bind() {
                            inputs.push(bind);
                        }
                        p.eat_stmt_end();
                        if p.pos == before && !p.check(&TokenKind::Dedent) {
                            p.advance();
                        }
                    }
                    p.eat(&TokenKind::Dedent);
                } else {
                    while !p.at_line_end() {
                        if let Some(bind) = p.parse_input_bind() {
                            inputs.push(bind);
                        }
                        if p.eat(&TokenKind::Semicolon).is_none() {
                            break;
                        }
                    }
                }
            } else if p.check_kw("parties") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                let line = p.consume_line_text();
                for entry in line.split(',') {
                    let trimmed = entry.trim();
                    if !trimmed.is_empty() {
                        parties.push(trimmed.to_string());
                    }
                }
            } else if p.check_kw("network") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                let nspan = p.peek().span;
                p.advance();
                p.advance();
                let _ = p.consume_line_text();
                p.error_at(
                    nspan,
                    "scenario `network:` clauses are not supported".to_string(),
                    Some("Remove the `network:` clause; scenario inputs and message steps are evaluated directly.".to_string()),
                );
            } else if p.check_kw("attack") && p.is_ident_at(1) {
                let astart = p.advance().span;
                if let Some(aname) = p.expect_ident("attack name") {
                    let (handlers, abody) = p.parse_attack_block_structured(&aname.node);
                    attacks.push(Spanned::new(
                        AttackBlock {
                            name: aname.node,
                            body: abody,
                            handlers,
                        },
                        astart.merge(p.prev_span()),
                    ));
                }
            } else if p.check_kw("expect") && matches!(p.peek_at(1).kind, TokenKind::Colon) {
                p.advance();
                p.advance();
                if p.eat(&TokenKind::Newline).is_some() && p.eat(&TokenKind::Indent).is_some() {
                    while !p.check(&TokenKind::Dedent) && !p.is_eof() {
                        expects.push(p.parse_expr());
                        p.eat(&TokenKind::Comma);
                        p.eat_stmt_end();
                    }
                    p.eat(&TokenKind::Dedent);
                } else {
                    while !p.at_line_end() {
                        expects.push(p.parse_expr());
                        if p.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                }
            } else if let Some(stmt) = p.parse_stmt() {
                steps.push(stmt);
            }
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_item(
                    self,
                    &mut inputs,
                    &mut parties,
                    &mut attacks,
                    &mut steps,
                    &mut expects,
                );
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_item(
                        self,
                        &mut inputs,
                        &mut parties,
                        &mut attacks,
                        &mut steps,
                        &mut expects,
                    );
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
            }
        }

        Some(Spanned::new(
            TopDecl::Scenario {
                attrs,
                name,
                target,
                seed,
                inputs,
                parties,
                attacks,
                steps,
                expects,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_input_bind(&mut self) -> Option<Spanned<InputBind>> {
        let start = self.peek().span;
        let target = self.parse_dot_path();
        if target.is_empty() {
            return None;
        }

        // Special form: `L.coins("zkp_nonce", round = 2) = 0x0000_0001`
        if target.last().map(|s| s.as_str()) == Some("coins") && self.eat(&TokenKind::LParen).is_some() {
            let label = match self.expect(TokenKind::Str(String::new()), "coin tape label") {
                Some(Token {
                    kind: TokenKind::Str(s),
                    ..
                }) => s,
                _ => String::new(),
            };
            let mut round: Option<Spanned<Expr>> = None;
            while self.eat(&TokenKind::Comma).is_some() {
                if self.check(&TokenKind::RParen) {
                    break;
                }
                let arg = self.parse_single_call_arg();
                match (&arg.name, arg.value) {
                    (Some(k), v) if k == "round" => round = Some(v),
                    (Some(k), _) => {
                        self.error_at(
                            start.merge(self.prev_span()),
                            format!("unknown coin tape argument `{k}` (expected `round = <int>`)"),
                            Some("Use `Party.coins(\"label\", round = r) = value`.".to_string()),
                        );
                    }
                    (None, _) => {}
                }
            }
            self.expect(TokenKind::RParen, "')'");
            self.expect(TokenKind::Eq, "'='");
            let value = self.parse_expr();
            return Some(Spanned::new(
                InputBind {
                    target,
                    index: None,
                    kind: InputBindKind::Coins { label, round, value },
                },
                start.merge(self.prev_span()),
            ));
        }

        let index = if self.eat(&TokenKind::LBracket).is_some() {
            let idx = self.parse_expr();
            self.expect(TokenKind::RBracket, "']'");
            Some(idx)
        } else {
            None
        };

        let kind = if self.eat(&TokenKind::Eq).is_some() {
            InputBindKind::Exact(self.parse_expr())
        } else if self.eat(&TokenKind::SampleArrow).is_some() {
            let dist = self.parse_expr();
            let constraint = if self.eat_kw("where").is_some() {
                Some(self.parse_expr())
            } else if matches!(self.peek().kind, TokenKind::Newline)
                && matches!(self.peek_at(1).kind, TokenKind::Indent)
                && self.check_kw_at(2, "where")
            {
                self.advance(); // Newline
                self.advance(); // Indent
                self.advance(); // 'where'
                let c = self.parse_expr();
                self.eat(&TokenKind::Newline);
                self.eat(&TokenKind::Dedent);
                Some(c)
            } else {
                None
            };
            InputBindKind::Random { dist, constraint }
        } else if self.eat(&TokenKind::LeftArrow).is_some() {
            InputBindKind::Generator(self.parse_expr())
        } else {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!("expected '=', '<-$', or '<-' in input binding, found {}", tok.kind.describe()),
                None,
            );
            return None;
        };

        Some(Spanned::new(
            InputBind {
                target,
                index,
                kind,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_attack_block_structured(
        &mut self,
        attack_name: &str,
    ) -> (Vec<AttackHandler>, Vec<Spanned<Stmt>>) {
        let mut handlers = Vec::new();
        let mut body = Vec::new();
        let parse_one = |p: &mut Parser<'_>,
                             handlers: &mut Vec<AttackHandler>,
                             body: &mut Vec<Spanned<Stmt>>| {
            if p.check_kw("on") && p.is_ident_at(1) {
                let hstart = p.peek().span;
                p.advance(); // 'on'
                let trigger_tok = p.advance();
                let trigger = match trigger_tok.kind {
                    TokenKind::Ident(s) => s,
                    TokenKind::Recv => "recv".to_string(),
                    _ => String::new(),
                };
                let args = if p.eat(&TokenKind::LParen).is_some() {
                    let (_, a) = p.parse_call_args_inner();
                    p.expect(TokenKind::RParen, "')'");
                    a
                } else {
                    Vec::new()
                };
                let capture = if p.eat_kw("as").is_some() {
                    p.expect_ident("capture name").map(|s| s.node)
                } else {
                    None
                };
                let hbody = p.parse_attack_action_block();
                if trigger != "msg" && trigger != "deliver" {
                    p.error_at(
                        trigger_tok.span,
                        format!(
                            "unsupported attack handler trigger `{trigger}` in attack `{attack_name}` (expected `msg` or `deliver`)"
                        ),
                        Some("Use `on msg(from = A, round = r) as cap:` or `on deliver as cap:`.".to_string()),
                    );
                }
                handlers.push(AttackHandler {
                    trigger,
                    args,
                    capture,
                    body: hbody,
                });
                let _ = hstart;
            } else if p.check_kw("forward") || p.check_kw("drop") || p.check_kw("inject") {
                if let Some(stmt) = p.parse_attack_stmt_compat() {
                    body.push(stmt);
                }
            } else if let Some(stmt) = p.parse_stmt() {
                body.push(stmt);
            }
        };
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return (handlers, body);
        }
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return (handlers, body);
        }
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else {
            while !self.at_line_end() {
                let before = self.pos;
                parse_one(self, &mut handlers, &mut body);
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        (handlers, body)
    }

    fn parse_attack_action_block(&mut self) -> Vec<AttackAction> {
        let mut actions = Vec::new();
        let parse_one = |p: &mut Parser<'_>, actions: &mut Vec<AttackAction>| {
            if p.check_kw("forward") {
                p.advance();
                let value = p.parse_expr();
                actions.push(AttackAction::Forward { value });
            } else if p.check_kw("drop") {
                p.advance();
                let value = p.parse_expr();
                actions.push(AttackAction::Drop { value });
            } else if p.check_kw("inject") {
                p.advance();
                let value = p.parse_expr();
                let mut args = Vec::new();
                if p.eat_kw("into").is_some() {
                    if p.eat(&TokenKind::LParen).is_some() {
                        let (_, extra) = p.parse_call_args_inner();
                        p.expect(TokenKind::RParen, "')'");
                        args.extend(extra);
                    } else {
                        args.push(CallArg {
                            name: Some("to".to_string()),
                            value: p.parse_expr(),
                        });
                    }
                }
                actions.push(AttackAction::Inject { value, args });
            } else if let Some(stmt) = p.parse_stmt() {
                actions.push(AttackAction::Stmt(stmt));
            }
        };
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                parse_one(self, &mut actions);
                while self.eat(&TokenKind::Semicolon).is_some() {}
                if self.pos == before && !self.check(&TokenKind::RBrace) {
                    self.advance();
                }
            }
            self.in_braced_block = prev;
            self.expect(TokenKind::RBrace, "'}'");
            return actions;
        }
        if self.eat(&TokenKind::Colon).is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                    let before = self.pos;
                    parse_one(self, &mut actions);
                    self.eat_stmt_end();
                    if self.pos == before && !self.check(&TokenKind::Dedent) {
                        self.advance();
                    }
                }
                self.eat(&TokenKind::Dedent);
                return actions;
            }
            let before = self.pos;
            parse_one(self, &mut actions);
            if self.pos == before {
                self.advance();
            }
            return actions;
        }
        actions
    }

    /// Backwards-compatible encoding of top-level attack actions into generic call statements.
    fn parse_attack_stmt_compat(&mut self) -> Option<Spanned<Stmt>> {
        let start = self.peek().span;
        if self.check_kw("forward") {
            let ftok = self.advance();
            let val = self.parse_expr();
            let sp = ftok.span.merge(val.span);
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("forward".to_string()), ftok.span)),
                        using: Vec::new(),
                        args: vec![CallArg { name: None, value: val }],
                    },
                    sp,
                )),
                sp,
            ));
        }
        if self.check_kw("drop") {
            let dtok = self.advance();
            let val = self.parse_expr();
            let sp = dtok.span.merge(val.span);
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("drop".to_string()), dtok.span)),
                        using: Vec::new(),
                        args: vec![CallArg { name: None, value: val }],
                    },
                    sp,
                )),
                sp,
            ));
        }
        if self.check_kw("inject") {
            let itok = self.advance();
            let cap = self.parse_expr();
            let mut args = vec![CallArg { name: None, value: cap }];
            if self.eat_kw("into").is_some() {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, extra) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    args.extend(extra);
                } else {
                    args.push(CallArg {
                        name: Some("into".to_string()),
                        value: self.parse_expr(),
                    });
                }
            }
            let sp = itok.span.merge(self.prev_span());
            return Some(Spanned::new(
                Stmt::Expr(Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident("inject".to_string()), itok.span)),
                        using: Vec::new(),
                        args,
                    },
                    sp,
                )),
                sp,
            ));
        }
        let _ = start;
        self.parse_stmt()
    }

    fn parse_detector_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'detector'
        let name = self.expect_ident("detector name")?.node;
        let ir_layer = if self.eat_kw("on").is_some() {
            self.expect_ident("IR layer")?.node
        } else {
            String::new()
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Detector {
                attrs,
                name,
                ir_layer,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_attack_model_decl(
        &mut self,
        attrs: Vec<Attr>,
        start: Span,
    ) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'attack_model'
        let name = self.expect_ident("attack_model name")?.node;
        let ir_layer = if self.eat_kw("on").is_some() {
            self.expect_ident("IR layer")?.node
        } else {
            String::new()
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::AttackModel {
                attrs,
                name,
                ir_layer,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_test_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'test'
        let name = match self.expect(TokenKind::Str(String::new()), "test name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Test { attrs, name, body },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_property_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'property'
        let name = match self.expect(TokenKind::Str(String::new()), "property name string") {
            Some(Token {
                kind: TokenKind::Str(s),
                ..
            }) => s,
            _ => String::new(),
        };
        let mut trials = 1000usize;
        if self.eat(&TokenKind::LParen).is_some() {
            let (_, args) = self.parse_call_args_inner();
            self.expect(TokenKind::RParen, "')'");
            let mut seen_trials = false;
            for arg in args {
                match arg.name.as_deref() {
                    Some("trials") => {
                        if seen_trials {
                            self.error_at(
                                arg.value.span,
                                "duplicate `trials` argument in property declaration".to_string(),
                                Some("Specify `trials = <positive integer>` once.".to_string()),
                            );
                            continue;
                        }
                        seen_trials = true;
                        match &arg.value.node {
                            Expr::Int(v) if *v > 0 => {
                                match usize::try_from(*v) {
                                    Ok(n) => trials = n,
                                    Err(_) => self.error_at(
                                        arg.value.span,
                                        format!("property `trials` value {v} is too large"),
                                        Some("Use a positive integer trial count that fits in usize.".to_string()),
                                    ),
                                }
                            }
                            Expr::Int(v) => {
                                self.error_at(
                                    arg.value.span,
                                    format!("property `trials` must be a positive integer, got {v}"),
                                    Some("Use `trials = <positive integer>` (e.g. `trials = 1000`).".to_string()),
                                );
                            }
                            _ => {
                                self.error_at(
                                    arg.value.span,
                                    "property `trials` must be a positive integer literal".to_string(),
                                    Some("Use `trials = <positive integer>` (e.g. `trials = 1000`).".to_string()),
                                );
                            }
                        }
                    }
                    Some(other) => {
                        self.error_at(
                            arg.value.span,
                            format!("unknown property argument `{other}`"),
                            Some("The only supported `property` argument is `trials = <positive integer>`.".to_string()),
                        );
                    }
                    None => {
                        self.error_at(
                            arg.value.span,
                            "unexpected positional argument in property declaration".to_string(),
                            Some("Use named argument `trials = <positive integer>`.".to_string()),
                        );
                    }
                }
            }
        }
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Property {
                attrs,
                name,
                trials,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_bench_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'bench'
        let name = if let TokenKind::Str(s) = self.peek().kind.clone() {
            self.advance();
            Some(s)
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Bench { attrs, name, body },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_fn_decl(&mut self, mut attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'fn'
        let name = if matches!(self.peek().kind, TokenKind::Verify) {
            self.advance();
            "verify".to_string()
        } else {
            self.expect_ident("function name")?.node
        };
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        if self.looks_like_type_attr_bracket() {
            attrs.extend(self.parse_inline_bracket_attrs());
        }
        // Optional `! EffectRow`
        if self.eat(&TokenKind::Bang).is_some() {
            if self.eat(&TokenKind::LBrace).is_some() {
                while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                    self.advance();
                }
                self.expect(TokenKind::RBrace, "'}'");
            } else {
                let _ = self.parse_dot_path();
            }
        }
        // Optional `@ Cost { key: expr, ... }`
        let cost = if self.eat(&TokenKind::At).is_some() {
            Some(self.parse_cost_spec())
        } else {
            None
        };
        // Optional `decreases Expr`
        let decreases = if self.eat_kw("decreases").is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        let body = self.parse_stmt_block();
        Some(Spanned::new(
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                cost,
                decreases,
                body,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn skip_balanced_braces(&mut self) {
        if self.eat(&TokenKind::LBrace).is_none() {
            return;
        }
        let mut depth = 1usize;
        while depth > 0 && !self.is_eof() {
            match self.advance().kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
        }
    }

    fn parse_cost_spec(&mut self) -> CostSpec {
        let start_tok = self.peek().clone();
        if !self.eat_kw("Cost").is_some() {
            self.error_at(
                start_tok.span,
                format!(
                    "expected `Cost` after `@`, found {}",
                    start_tok.kind.describe()
                ),
                Some("Write `@ Cost { time: O(n), ... }`.".to_string()),
            );
            // Recover to the next header delimiter so parsing can continue.
            while !self.check(&TokenKind::Colon)
                && !self.check(&TokenKind::LBrace)
                && !self.check_kw("decreases")
                && !self.is_eof()
            {
                self.advance();
            }
            return CostSpec::default();
        }
        if self.eat(&TokenKind::LBrace).is_none() {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                format!(
                    "expected `{{` after `@ Cost`, found {}",
                    tok.kind.describe()
                ),
                Some("Write `@ Cost { time: O(n) }` with at least one cost axis.".to_string()),
            );
            while !self.check(&TokenKind::Colon)
                && !self.check_kw("decreases")
                && !matches!(self.peek().kind, TokenKind::LBrace | TokenKind::Newline | TokenKind::Eof)
            {
                self.advance();
            }
            return CostSpec::default();
        }
        let mut spec = CostSpec::default();
        let mut seen_keys = std::collections::BTreeSet::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let key_tok = match self.peek().kind.clone() {
                TokenKind::Ident(s) => {
                    let tok = self.advance();
                    (s, tok.span)
                }
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!(
                            "expected cost axis (`time`, `rounds`, `queries`, `space`, `comm_bits`), found {}",
                            tok.kind.describe()
                        ),
                        None,
                    );
                    // Consume until comma/rbrace to avoid an infinite loop.
                    while !self.check(&TokenKind::Comma)
                        && !self.check(&TokenKind::RBrace)
                        && !self.is_eof()
                    {
                        self.advance();
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                    continue;
                }
            };
            let (key, key_span) = key_tok;
            if !matches!(
                key.as_str(),
                "time" | "rounds" | "queries" | "space" | "comm_bits"
            ) {
                self.error_at(
                    key_span,
                    format!("unknown cost axis `{key}`"),
                    Some("Allowed cost axes are: time, rounds, queries, space, comm_bits.".to_string()),
                );
            } else if !seen_keys.insert(key.clone()) {
                self.error_at(
                    key_span,
                    format!("duplicate cost axis `{key}`"),
                    Some("Specify each cost axis at most once.".to_string()),
                );
            }
            if self.eat(&TokenKind::Colon).is_none() {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    format!("expected `:` after cost axis `{key}`, found {}", tok.kind.describe()),
                    Some("Use `time: O(n)` syntax.".to_string()),
                );
            }
            let value = self.parse_expr();
            match key.as_str() {
                "time" => spec.time = Some(value),
                "rounds" => spec.rounds = Some(value),
                "queries" => spec.queries = Some(value),
                "space" => spec.space = Some(value),
                "comm_bits" => spec.comm_bits = Some(value),
                _ => {}
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RBrace, "'}'");
        spec
    }

    fn parse_sketch_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'sketch'
        let name = self.expect_ident("sketch name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let ret = if self.eat(&TokenKind::Arrow).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        Some(Spanned::new(
            TopDecl::Sketch {
                attrs,
                name,
                params,
                ret,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_lemma_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'lemma'
        let name = self.expect_ident("lemma name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let headers = self.parse_theorem_headers();
        let proof = if self.eat_kw("proof").is_some() {
            self.parse_proof_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Lemma {
                attrs,
                name,
                params,
                headers,
                proof,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_theorem_decl(&mut self, attrs: Vec<Attr>, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'theorem'
        let name = self.expect_ident("theorem name")?.node;
        let params = if self.check(&TokenKind::LParen) {
            self.parse_param_list()
        } else {
            Vec::new()
        };
        let headers = self.parse_theorem_headers();
        let proof = if self.eat_kw("proof").is_some() {
            self.parse_proof_block()
        } else {
            Vec::new()
        };
        let refine = if self.check_kw("refine")
            && matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::LBrace)
        {
            self.advance();
            self.parse_refine_block()
        } else {
            Vec::new()
        };
        Some(Spanned::new(
            TopDecl::Theorem {
                attrs,
                name,
                params,
                headers,
                proof,
                refine,
            },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_theorem_headers(&mut self) -> TheoremHeaders {
        let mut h = TheoremHeaders::default();
        self.eat(&TokenKind::Newline);
        let mut indented = false;
        if matches!(self.peek().kind, TokenKind::Indent) && self.is_theorem_header_at(1) {
            self.advance();
            indented = true;
        }
        while self.is_theorem_header_at(0) {
            let kw = match self.advance().kind {
                TokenKind::Ident(s) => s,
                _ => break,
            };
            match kw.as_str() {
                "requires" => loop {
                    h.requires.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "assuming" => loop {
                    h.assuming.push(self.parse_expr());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                },
                "threat" => {
                    self.eat(&TokenKind::Colon);
                    h.threat = Some(self.consume_threat_text());
                }
                "claim" => {
                    self.eat(&TokenKind::Colon);
                    let lhs = self.parse_expr();
                    // Spec 15 D12: contextual `claim: <Scheme> is <Notion>`
                    let claim_expr = if self.eat_kw("is").is_some() {
                        let rhs = self.parse_expr();
                        let sp = lhs.span.merge(rhs.span);
                        Spanned::new(
                            Expr::Binary {
                                op: BinOp::IsNotion,
                                lhs: Box::new(lhs),
                                rhs: Box::new(rhs),
                            },
                            sp,
                        )
                    } else {
                        lhs
                    };
                    h.claim = Some(claim_expr);
                }
                "bound" => {
                    self.eat(&TokenKind::Colon);
                    h.bound = Some(self.parse_expr());
                }
                _ => break,
            }
            self.eat_stmt_end();
        }
        if indented {
            self.eat(&TokenKind::Dedent);
        }
        h
    }

    fn is_theorem_header_at(&self, offset: usize) -> bool {
        matches!(
            &self.peek_at(offset).kind,
            TokenKind::Ident(s)
                if matches!(s.as_str(), "requires" | "assuming" | "threat" | "claim" | "bound")
        )
    }

    fn parse_proof_block(&mut self) -> Vec<Spanned<ProofItem>> {
        let mut items = Vec::new();
        if self.eat(&TokenKind::LBrace).is_some() {
            let prev = self.in_braced_block;
            self.in_braced_block = true;
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
                }
                while self.eat(&TokenKind::Semicolon).is_some() {}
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
        if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) {
                    self.advance();
                }
            }
            self.eat(&TokenKind::Dedent);
        } else {
            while !self.at_line_end() {
                if let Some(item) = self.parse_proof_item() {
                    items.push(item);
                }
                if self.eat(&TokenKind::Semicolon).is_none() {
                    break;
                }
            }
        }
        items
    }

    fn parse_proof_item(&mut self) -> Option<Spanned<ProofItem>> {
        let start = self.peek().span;

        if self.check_kw("case") {
            self.advance();
            let kind_ident = self.expect_ident("case kind")?;
            let kind = match CaseKind::parse(&kind_ident.node) {
                Some(k) => k,
                None => {
                    self.error_at(
                        kind_ident.span,
                        format!(
                            "unknown case kind `{}` (expected `honest`, `corrupt`, `malicious`, or `sim`)",
                            kind_ident.node
                        ),
                        Some(
                            "Use a closed case kind: `case honest:`, `case corrupt(<party>):`, `case malicious(<party>):`, or `case sim(<party>):`."
                                .to_string(),
                        ),
                    );
                    CaseKind::Honest
                }
            };
            let mut parties = Vec::new();
            if self.eat(&TokenKind::LParen).is_some() {
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    if let Some(p) = self.expect_ident("party name") {
                        parties.push(p.node);
                    } else {
                        break;
                    }
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
            }
            let using = if self.eat_kw("using").is_some() {
                Some(self.parse_expr())
            } else {
                None
            };
            let body = self.parse_proof_block();
            return Some(Spanned::new(
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                },
                start.merge(self.prev_span()),
            ));
        }

        if self.check_kw("game") && self.is_ident_at(1) {
            if let Some(decl) = self.parse_game_decl(Vec::new(), start) {
                if let TopDecl::Game {
                    name,
                    base,
                    patches,
                    body,
                    ..
                } = decl.node
                {
                    return Some(Spanned::new(
                        ProofItem::Game {
                            name,
                            base,
                            patches,
                            body,
                        },
                        decl.span,
                    ));
                }
            }
            return None;
        }

        if self.check_kw("by") {
            self.advance();
            let mut strategy = self.parse_hop_strategy();
            if self.is_pipe_loss_at(0) {
                self.advance(); // '|'
                self.advance(); // 'loss'
                self.advance(); // ':'
                strategy.loss = Some(Box::new(self.parse_expr()));
            }
            return Some(Spanned::new(
                ProofItem::ByStrategy(strategy),
                start.merge(self.prev_span()),
            ));
        }

        if self.check_kw("check_bound") {
            self.advance();
            let lhs = self.parse_check_bound_expr();
            self.expect(TokenKind::Le, "'<='");
            let rhs = self.parse_check_bound_expr();
            return Some(Spanned::new(
                ProofItem::CheckBound { lhs, rhs },
                start.merge(self.prev_span()),
            ));
        }

        // Could be a hop chain (`A ~> B by ... ~> C by ...`) or a regular Stmt.
        // Parse an expression first if not starting a statement keyword.
        if !self.starts_special_stmt() {
            let expr = self.parse_expr();
            let is_hop = self.check(&TokenKind::HopArrow)
                || (matches!(self.peek().kind, TokenKind::Newline)
                    && matches!(self.peek_at(1).kind, TokenKind::Indent)
                    && matches!(self.peek_at(2).kind, TokenKind::HopArrow));
            if is_hop {
                let mut hops = Vec::new();
                let mut indented = false;
                if matches!(self.peek().kind, TokenKind::Newline) {
                    self.advance();
                    self.advance();
                    indented = true;
                }
                while self.eat(&TokenKind::HopArrow).is_some() {
                    let hop_span = self.prev_span();
                    let prev_by = self.stop_before_by;
                    self.stop_before_by = true;
                    let target = if self.at_line_end()
                        || self.check_kw("by")
                        || self.is_pipe_loss_at(0)
                    {
                        self.error_at(
                            hop_span,
                            "hop arrow `~>` requires a target game expression".to_string(),
                            Some("Write `G0 ~> G1 by <strategy>`.".to_string()),
                        );
                        Spanned::new(Expr::Ident("<error>".to_string()), hop_span)
                    } else {
                        self.parse_expr()
                    };
                    self.stop_before_by = prev_by;
                    let strategy = if self.eat_kw("by").is_some() {
                        self.parse_hop_strategy()
                    } else {
                        self.error_at(
                            hop_span.merge(target.span),
                            "hop arrow `~>` requires a `by <strategy>` justification".to_string(),
                            Some("Write `G0 ~> G1 by <strategy>` (e.g. `by eq`, `by reduction(R)`, `by assumption(DDH)`).".to_string()),
                        );
                        HopStrategy {
                            kind: String::new(),
                            detail: String::new(),
                            args: Vec::new(),
                            loss: None,
                        }
                    };
                    let loss = if self.is_pipe_loss_at(0) {
                        self.advance(); // '|'
                        self.advance(); // 'loss'
                        self.advance(); // ':'
                        Some(self.parse_expr())
                    } else {
                        None
                    };
                    hops.push(HopStep {
                        target,
                        strategy,
                        loss,
                    });
                    if matches!(self.peek().kind, TokenKind::Newline)
                        && matches!(self.peek_at(1).kind, TokenKind::HopArrow)
                    {
                        self.advance();
                    }
                }
                if indented {
                    self.eat(&TokenKind::Newline);
                    self.eat(&TokenKind::Dedent);
                }
                return Some(Spanned::new(
                    ProofItem::HopChain { start: expr, hops },
                    start.merge(self.prev_span()),
                ));
            }
            // Fall through: check assignment/sample/recv/expr stmt.
            let stmt = self.finish_expr_stmt(expr, start);
            let sp = stmt.span;
            return Some(Spanned::new(ProofItem::Stmt(stmt.node), sp));
        }

        let stmt = self.parse_stmt()?;
        let sp = stmt.span;
        Some(Spanned::new(ProofItem::Stmt(stmt.node), sp))
    }

    fn parse_check_bound_expr(&mut self) -> Spanned<Expr> {
        let prev_sp = self.peek().span;
        if self.check_kw("case") && self.is_ident_at(1) {
            let cs = self.advance().span;
            let kind = self.advance();
            let kind_name = match kind.kind.clone() {
                TokenKind::Ident(s) => s,
                _ => unreachable!(),
            };
            if CaseKind::parse(&kind_name).is_none() {
                self.error_at(
                    kind.span,
                    format!(
                        "unknown case kind `{kind_name}` in check_bound (expected `honest`, `corrupt`, `malicious`, or `sim`)"
                    ),
                    Some("Reference a valid case kind in `check_bound`.".to_string()),
                );
            }
            let args = if self.eat(&TokenKind::LParen).is_some() {
                let (_, a) = self.parse_call_args_inner();
                self.expect(TokenKind::RParen, "')'");
                a
            } else {
                Vec::new()
            };
            let end = self.prev_span();
            return Spanned::new(
                Expr::Call {
                    callee: Box::new(Spanned::new(Expr::Ident(format!("case_{kind_name}")), cs.merge(kind.span))),
                    using: Vec::new(),
                    args,
                },
                prev_sp.merge(end),
            );
        }
        // Handle `max(case corrupt(L), case corrupt(S))` inside check_bound.
        if let TokenKind::Ident(name) = self.peek().kind.clone() {
            if matches!(self.peek_at(1).kind, TokenKind::LParen) && (name == "max" || name == "min") {
                let ctok = self.advance();
                self.advance(); // '('
                let mut args = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    let v = self.parse_check_bound_expr();
                    args.push(CallArg { name: None, value: v });
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let end = self
                    .expect(TokenKind::RParen, "')'")
                    .map(|t| t.span)
                    .unwrap_or_else(|| self.prev_span());
                return Spanned::new(
                    Expr::Call {
                        callee: Box::new(Spanned::new(Expr::Ident(name), ctok.span)),
                        using: Vec::new(),
                        args,
                    },
                    ctok.span.merge(end),
                );
            }
        }
        // Parse expression stopping before `<=` so `lhs <= rhs` splits cleanly.
        self.parse_expr_bp(7)
    }

    fn parse_hop_strategy(&mut self) -> HopStrategy {
        let prev_loss = self.stop_before_pipe_loss;
        self.stop_before_pipe_loss = true;

        let kind = self
            .expect_ident("proof strategy")
            .map(|s| s.node)
            .unwrap_or_default();
        let mut detail = String::new();
        let mut args = Vec::new();

        match kind.as_str() {
            "reduce" => {
                let atom = self.parse_expr_no_using();
                let atom_txt = self.slice_tokens_text(atom.span.start, atom.span.end);
                detail = atom_txt;
                args.push(atom);
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            "hybrid" => {
                let var = self
                    .expect_ident("hybrid index variable")
                    .map(|s| s.node)
                    .unwrap_or_default();
                self.expect(TokenKind::In, "'in'");
                let range = self.parse_expr_no_using();
                detail = var;
                args.push(range);
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            "bad_event" => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, call_args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    for a in call_args {
                        args.push(a.value);
                    }
                }
                if self.eat_kw("using").is_some() {
                    let u = self.parse_expr();
                    detail = self.slice_tokens_text(u.span.start, u.span.end);
                    args.push(u);
                }
            }
            "h_coeff" => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let mut parts = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        self.skip_layout();
                        if self.check(&TokenKind::RParen) {
                            break;
                        }
                        let named = if let TokenKind::Ident(n) = self.peek().kind.clone() {
                            if matches!(self.peek_at(1).kind, TokenKind::Colon | TokenKind::Eq) {
                                self.advance();
                                self.advance();
                                Some(n)
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let val = self.parse_expr();
                        let val_txt = self.slice_tokens_text(val.span.start, val.span.end);
                        if let Some(n) = named {
                            parts.push(format!("{n}={val_txt}"));
                        } else {
                            parts.push(val_txt);
                        }
                        args.push(val);
                        self.skip_layout();
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                    detail = parts.join(", ");
                } else if !self.at_line_end() && !self.is_pipe_loss_at(0) && !self.check_kw("using") {
                    let arg = self.parse_expr_no_using();
                    detail = self.slice_tokens_text(arg.span.start, arg.span.end);
                    args.push(arg);
                }
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
            _ => {
                if self.eat(&TokenKind::LParen).is_some() {
                    let (_, call_args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    for a in call_args {
                        if let Some(n) = a.name {
                            if !detail.is_empty() {
                                detail.push_str(", ");
                            }
                            detail.push_str(&n);
                        }
                        args.push(a.value);
                    }
                }
                if self.eat_kw("using").is_some() {
                    args.push(self.parse_expr());
                }
            }
        }

        self.stop_before_pipe_loss = prev_loss;
        HopStrategy {
            kind,
            detail,
            args,
            loss: None,
        }
    }

    fn parse_expr_no_using(&mut self) -> Spanned<Expr> {
        // Parse expression stopping at contextual `using` or `| loss:`.
        let prev = self.stop_before_by;
        self.stop_before_by = true;
        let e = self.parse_expr();
        self.stop_before_by = prev;
        e
    }

    fn parse_refine_decl(&mut self, start: Span) -> Option<Spanned<TopDecl>> {
        self.advance(); // 'refine'
        let target = self.expect_ident("theorem name")?.node;
        let body = self.parse_refine_block();
        Some(Spanned::new(
            TopDecl::Refine { target, body },
            start.merge(self.prev_span()),
        ))
    }

    fn parse_refine_block(&mut self) -> Vec<Spanned<Stmt>> {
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
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let before = self.pos;
                if let Some(s) = self.parse_refine_entry() {
                    record(&mut stmts, &mut seen_fields, self, s);
                }
                self.eat(&TokenKind::Semicolon);
                self.skip_newlines();
                if self.pos == before && !self.check(&TokenKind::RBrace) {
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
            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
                let before = self.pos;
                if let Some(s) = self.parse_refine_entry() {
                    record(&mut stmts, &mut seen_fields, self, s);
                }
                self.eat_stmt_end();
                if self.pos == before && !self.check(&TokenKind::Dedent) {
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
                            while !self.check(&TokenKind::Dedent) && !self.is_eof() {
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

    fn consume_line_text(&mut self) -> String {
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
    fn consume_threat_text(&mut self) -> String {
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

    // ------------------------------------------------------------------
    // Params & Types
    // ------------------------------------------------------------------

    fn parse_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        if self.expect(TokenKind::LParen, "'('").is_none() {
            return params;
        }
        while !self.check(&TokenKind::RParen) && !self.is_eof() {
            if let Some(p) = self.parse_param() {
                params.push(p);
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen, "')'");
        params
    }

    fn parse_unparen_param_list(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        while !self.at_line_end() {
            if let Some(p) = self.parse_param() {
                params.push(p);
            } else {
                break;
            }
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        params
    }

    fn parse_param(&mut self) -> Option<Param> {
        let is_secparam = self.eat_kw("secparam").is_some();
        let is_const = self.eat_kw("const").is_some();
        let name_tok = self.expect_ident("parameter name")?;
        let name = name_tok.node;
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            let parsed_ty = self.parse_type();
            if self.looks_like_type_attr_bracket() {
                let _ = self.parse_inline_bracket_attrs();
            }
            Some(parsed_ty)
        } else {
            None
        };
        let default = if self.eat(&TokenKind::Eq).is_some() {
            Some(self.parse_expr())
        } else {
            None
        };
        if is_secparam && default.is_none() {
            self.error_at(
                name_tok.span,
                format!(
                    "secparam parameter `{name}` requires an explicit default value (e.g. `secparam {name} = 128`)"
                ),
                Some(format!("Write `secparam {name} = <value>`; omitting the default silently assumed 128.")),
            );
        }
        Some(Param {
            name,
            ty,
            default,
            is_secparam,
            is_const,
        })
    }

    fn parse_type(&mut self) -> TypeExpr {
        let span = self.peek().span;
        if !self.enter_nesting(span, "type") {
            return TypeExpr::Named {
                path: vec!["_".to_string()],
                args: Vec::new(),
            };
        }
        let res = self.parse_type_inner();
        self.leave_nesting();
        res
    }

    fn parse_type_inner(&mut self) -> TypeExpr {
        let base = if self.eat(&TokenKind::LParen).is_some() {
            let mut tys = Vec::new();
            while !self.check(&TokenKind::RParen) && !self.is_eof() {
                tys.push(self.parse_type());
                if self.eat(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect(TokenKind::RParen, "')'");
            if tys.len() == 1 {
                tys.into_iter().next().unwrap()
            } else {
                TypeExpr::Tuple(tys)
            }
        } else {
            let path = self.parse_dot_path();
            if path.is_empty() {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    format!("expected type, found {}", tok.kind.describe()),
                    None,
                );
                return TypeExpr::Named {
                    path: vec!["_".to_string()],
                    args: Vec::new(),
                };
            }
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if path.len() == 1 && head == "Bits" && self.eat(&TokenKind::LParen).is_some() {
                let len = if self.eat(&TokenKind::Star).is_some() {
                    None
                } else {
                    Some(Box::new(self.parse_expr()))
                };
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Bits(len)
            } else if path.len() == 1 && head == "Word" && self.eat(&TokenKind::LParen).is_some() {
                let w = self.parse_expr();
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Word(Box::new(w))
            } else if path.len() == 1 && head == "Circuit" && self.eat(&TokenKind::LParen).is_some()
            {
                let first = self.parse_type();
                let (input, output) = if let TypeExpr::Fn { params, ret } = first {
                    let inp = if params.len() == 1 {
                        params.into_iter().next().unwrap()
                    } else {
                        TypeExpr::Tuple(params)
                    };
                    (inp, *ret)
                } else {
                    self.expect(TokenKind::Arrow, "'->'");
                    let out = self.parse_type();
                    (first, out)
                };
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Circuit {
                    input: Box::new(input),
                    output: Box::new(output),
                }
            } else if path.len() == 1 && head == "Fn" && self.eat(&TokenKind::LParen).is_some() {
                let mut params = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() {
                    params.push(self.parse_type());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
                let ret = if self
                    .expect(TokenKind::Arrow, "'->' in Fn(...) -> Ret type")
                    .is_some()
                {
                    self.parse_type()
                } else {
                    TypeExpr::Named {
                        path: vec!["_".to_string()],
                        args: Vec::new(),
                    }
                };
                TypeExpr::Fn {
                    params,
                    ret: Box::new(ret),
                }
            } else if path.len() == 1 && head == "Share" && self.eat(&TokenKind::LParen).is_some() {
                let inner = self.parse_type();
                self.expect(TokenKind::Comma, "','");
                let threshold = self.parse_expr();
                if self.eat(&TokenKind::Comma).is_some() {
                    let _ = self.expect_ident("share mode");
                }
                self.expect(TokenKind::RParen, "')'");
                TypeExpr::Share {
                    inner: Box::new(inner),
                    threshold: Box::new(threshold),
                }
            } else {
                let args = if self.eat(&TokenKind::LParen).is_some() {
                    let mut list = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        list.push(self.parse_type_arg());
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                    list
                } else {
                    Vec::new()
                };
                TypeExpr::Named { path, args }
            }
        };

        // Postfix array/list suffixes: `Elem[*]`, `Byte[16]`, `T[]`
        // Do not consume inline attribute brackets like `Byte [constant_time, ddt, lat]`.
        let mut ty = base;
        while self.check(&TokenKind::LBracket)
            && !self.looks_like_type_attr_bracket()
        {
            self.advance(); // '['
            let len = if self.check(&TokenKind::RBracket) {
                None
            } else if self.eat(&TokenKind::Star).is_some() {
                None
            } else {
                Some(Box::new(self.parse_expr()))
            };
            self.expect(TokenKind::RBracket, "']'");
            ty = TypeExpr::Array {
                elem: Box::new(ty),
                len,
            };
        }

        // Function type arrow: `A -> B`
        if self.eat(&TokenKind::Arrow).is_some() {
            let ret = self.parse_type();
            let params = match ty {
                TypeExpr::Tuple(ts) => ts,
                other => vec![other],
            };
            return TypeExpr::Fn {
                params,
                ret: Box::new(ret),
            };
        }
        ty
    }

    fn parse_type_arg(&mut self) -> TypeArg {
        if self.eat(&TokenKind::Star).is_some() {
            TypeArg::Star
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && matches!(self.peek_at(1).kind, TokenKind::Eq)
        {
            let name = match self.advance().kind {
                TokenKind::Ident(s) => s,
                _ => unreachable!(),
            };
            self.advance(); // '='
            let value = self.parse_type_arg_value();
            TypeArg::Named {
                name,
                value: Box::new(value),
            }
        } else {
            self.parse_type_arg_value()
        }
    }

    fn parse_type_arg_value(&mut self) -> TypeArg {
        if self.eat(&TokenKind::Star).is_some() {
            TypeArg::Star
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && !matches!(
                self.peek_at(1).kind,
                TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::Star
                    | TokenKind::Slash
                    | TokenKind::Percent
                    | TokenKind::Caret
            )
        {
            TypeArg::Type(self.parse_type())
        } else {
            TypeArg::Expr(self.parse_expr())
        }
    }

    fn parse_dot_path(&mut self) -> Vec<String> {
        let mut path = Vec::new();
        if let Some(first) = self.expect_ident("identifier") {
            path.push(first.node);
            while self.check(&TokenKind::Dot) {
                if let Some(seg) = self.peek_field_name_at(1) {
                    self.advance(); // '.'
                    self.advance(); // field
                    path.push(seg);
                } else {
                    break;
                }
            }
        }
        path
    }

    fn peek_field_name_at(&self, offset: usize) -> Option<String> {
        match &self.peek_at(offset).kind {
            TokenKind::Ident(s) => Some(s.clone()),
            _ => None,
        }
    }

    // ------------------------------------------------------------------
    // Statements & Blocks
    // ------------------------------------------------------------------

    fn parse_stmt_block(&mut self) -> Vec<Spanned<Stmt>> {
        if self.check(&TokenKind::LBrace) {
            return self.parse_braced_stmt_block();
        }
        let mut stmts = Vec::new();
        if self.expect(TokenKind::Colon, "':' or '{'").is_none() {
            return stmts;
        }
        if self.eat(&TokenKind::Newline).is_some() {
            if self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    let before = self.pos;
                    let errs_before = self.errors.len();
                    if let Some(s) = self.parse_stmt() {
                        stmts.push(s);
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
            while !self.at_line_end() && !self.check(&TokenKind::Else) && !self.nesting_limit_hit {
                let before = self.pos;
                let errs_before = self.errors.len();
                if let Some(s) = self.parse_stmt() {
                    stmts.push(s);
                }
                if !self.finish_inline_stmt(errs_before, true) {
                    break;
                }
                if self.pos == before {
                    break;
                }
            }
        }
        stmts
    }

    fn parse_braced_stmt_block(&mut self) -> Vec<Spanned<Stmt>> {
        let mut stmts = Vec::new();
        self.expect(TokenKind::LBrace, "'{'");
        let prev = self.in_braced_block;
        self.in_braced_block = true;
        while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
            let before = self.pos;
            let errs_before = self.errors.len();
            if let Some(s) = self.parse_stmt() {
                stmts.push(s);
                self.require_stmt_terminator(errs_before);
            } else {
                while self.eat(&TokenKind::Semicolon).is_some() {}
            }
            if self.pos == before && !self.check(&TokenKind::RBrace) {
                if self.errors.len() == errs_before {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("unexpected token {}", tok.kind.describe()),
                        Some("Expected a statement; remove this token or fix the syntax.".to_string()),
                    );
                }
                self.advance();
            }
        }
        self.in_braced_block = prev;
        self.expect(TokenKind::RBrace, "'}'");
        stmts
    }

    fn starts_special_stmt(&self) -> bool {
        match &self.peek().kind {
            TokenKind::If
            | TokenKind::For
            | TokenKind::While
            | TokenKind::Loop
            | TokenKind::Match
            | TokenKind::Return
            | TokenKind::Break
            | TokenKind::Continue
            | TokenKind::Verify
            | TokenKind::Abort
            | TokenKind::Send => true,
            TokenKind::Ident(s) => match s.as_str() {
                "print" | "log" | "assert" | "deliver" | "leak" | "time" | "bigo" | "big_o" | "plot" => {
                    matches!(self.peek_at(1).kind, TokenKind::LParen)
                }
                "step" => self.check_kw_at(1, "round"),
                "output" | "yield" => self.starts_expr_after_output_kw(),
                "let" => {
                    self.check_kw_at(1, "mut")
                        || matches!(
                            self.peek_at(1).kind,
                            TokenKind::Ident(_) | TokenKind::LParen
                        )
                }
                "field" => {
                    self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq)
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn starts_expr_after_kw(&self) -> bool {
        !matches!(
            self.peek_at(1).kind,
            TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::PercentEq
                | TokenKind::XorEq
                | TokenKind::AmpEq
                | TokenKind::PipeEq
                | TokenKind::ShlEq
                | TokenKind::ShrEq
                | TokenKind::PipeGt
                | TokenKind::SampleArrow
                | TokenKind::LeftArrow
                | TokenKind::Colon
                | TokenKind::Dot
                | TokenKind::LBracket
                | TokenKind::LParen
                | TokenKind::Comma
                | TokenKind::Semicolon
                | TokenKind::Newline
                | TokenKind::Dedent
                | TokenKind::Eof
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::RBrace
                | TokenKind::EqEq
                | TokenKind::NotEq
                | TokenKind::Lt
                | TokenKind::Le
                | TokenKind::Gt
                | TokenKind::Ge
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Caret
                | TokenKind::Amp
                | TokenKind::Pipe
                | TokenKind::And
                | TokenKind::Or
                | TokenKind::Xor
                | TokenKind::In
        )
    }

    fn starts_unary_after_kw(&self) -> bool {
        let op = self.peek_at(1);
        let arg = self.peek_at(2);
        matches!(op.kind, TokenKind::Minus)
            && op.span.end == arg.span.start
            && matches!(
                arg.kind,
                TokenKind::Int { .. }
                    | TokenKind::Float { .. }
                    | TokenKind::Ident(_)
                    | TokenKind::LParen
                    | TokenKind::Minus
            )
    }

    fn starts_expr_after_output_kw(&self) -> bool {
        self.starts_expr_after_kw()
            || matches!(self.peek_at(1).kind, TokenKind::LParen)
            || self.starts_unary_after_kw()
            || (matches!(self.peek_at(1).kind, TokenKind::LBracket)
                && self.peek_at(1).span.start > self.peek().span.end)
            || (self.in_proto_block
                && matches!(
                    self.peek_at(1).kind,
                    TokenKind::Minus | TokenKind::Tilde | TokenKind::Bang | TokenKind::Not
                ))
    }

    fn parse_stmt(&mut self) -> Option<Spanned<Stmt>> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "statement") {
            return None;
        }
        let res = self.parse_stmt_inner();
        self.leave_nesting();
        res
    }

    fn parse_stmt_inner(&mut self) -> Option<Spanned<Stmt>> {
        let start = self.peek().span;
        match self.peek().kind.clone() {
            TokenKind::If => return Some(self.parse_if_stmt(start)),
            TokenKind::For => return Some(self.parse_for_stmt(start)),
            TokenKind::While => return Some(self.parse_while_stmt(start)),
            TokenKind::Loop => {
                self.advance();
                let errs_before = self.errors.len();
                let body = self.parse_stmt_block();
                if body.is_empty() && self.errors.len() == errs_before {
                    self.error_at(
                        start.merge(self.prev_span()),
                        "`loop` body cannot be empty".to_string(),
                        Some("Add at least one statement (e.g. `break`) inside the `loop` body.".to_string()),
                    );
                }
                return Some(Spanned::new(
                    Stmt::Loop { body },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Match => return Some(self.parse_match_stmt(start)),
            TokenKind::Return => {
                self.advance();
                let val = if self.at_line_end() {
                    None
                } else {
                    Some(self.parse_expr())
                };
                return Some(Spanned::new(
                    Stmt::Return(val),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Break => {
                self.advance();
                let val = if self.at_line_end() {
                    None
                } else {
                    Some(self.parse_expr())
                };
                return Some(Spanned::new(
                    Stmt::Break(val),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Continue => {
                self.advance();
                return Some(Spanned::new(Stmt::Continue, start));
            }
            TokenKind::Verify => {
                self.advance();
                let cond = self.parse_expr();
                let abort_msg = if self.eat(&TokenKind::Else).is_some() {
                    self.expect(TokenKind::Abort, "'abort'");
                    self.parse_optional_abort_msg()
                } else {
                    None
                };
                return Some(Spanned::new(
                    Stmt::Verify { cond, abort_msg },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Abort => {
                self.advance();
                let msg = self.parse_optional_abort_msg();
                return Some(Spanned::new(
                    Stmt::Abort(msg),
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Send => {
                self.advance();
                let msg = self.parse_expr();
                if !self.eat_kw("to").is_some() {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!("expected 'to' after send message, found {}", tok.kind.describe()),
                        None,
                    );
                }
                let to = self
                    .expect_ident("recipient party")
                    .map(|s| s.node)
                    .unwrap_or_default();
                return Some(Spanned::new(
                    Stmt::Send { msg, to },
                    start.merge(self.prev_span()),
                ));
            }
            TokenKind::Ident(ref kw) => match kw.as_str() {
                "let" if self.starts_special_stmt() => {
                    return Some(self.parse_let_stmt(start));
                }
                "field"
                    if self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq) =>
                {
                    self.advance(); // 'field'
                    let name = self.expect_ident("field name")?.node;
                    self.expect(TokenKind::Eq, "'='");
                    let value = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Assign {
                            pattern: Pattern::Ident(name),
                            ty: None,
                            value,
                        },
                        start.merge(self.prev_span()),
                    ));
                }
                "print" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    let exprs = args.into_iter().map(|a| a.value).collect();
                    return Some(Spanned::new(
                        Stmt::Print(exprs),
                        start.merge(self.prev_span()),
                    ));
                }
                "log" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    let exprs = args.into_iter().map(|a| a.value).collect();
                    return Some(Spanned::new(
                        Stmt::Log(exprs),
                        start.merge(self.prev_span()),
                    ));
                }
                "assert" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let cond = self.parse_expr();
                    let msg = if self.eat(&TokenKind::Comma).is_some() {
                        match self.peek().kind.clone() {
                            TokenKind::Str(s) => {
                                self.advance();
                                Some(s)
                            }
                            _ => {
                                let _ = self.parse_expr();
                                None
                            }
                        }
                    } else {
                        None
                    };
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Assert { cond, msg },
                        start.merge(self.prev_span()),
                    ));
                }
                "deliver" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let party = self
                        .expect_ident("party name")
                        .map(|s| s.node)
                        .unwrap_or_default();
                    self.expect(TokenKind::Comma, "','");
                    let msg = self.parse_expr();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Deliver { party, msg },
                        start.merge(self.prev_span()),
                    ));
                }
                "leak" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Leak(args),
                        start.merge(self.prev_span()),
                    ));
                }
                "leak"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                            | TokenKind::Eof
                    ) =>
                {
                    let kw_tok = self.advance();
                    self.error_at(
                        kw_tok.span,
                        "`leak` statement requires at least one argument".to_string(),
                        Some("Write `leak(<expr>, ...)` (e.g. `leak(msg_len = |m|)`).".to_string()),
                    );
                    return None;
                }
                "output" if self.starts_expr_after_output_kw() => {
                    self.advance();
                    let val = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Output(val),
                        start.merge(self.prev_span()),
                    ));
                }
                "output"
                    if matches!(
                        self.peek_at(1).kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RBrace
                            | TokenKind::Eof
                    ) =>
                {
                    let kw_tok = self.advance();
                    self.error_at(
                        kw_tok.span,
                        "`output` statement requires a value expression".to_string(),
                        Some("Write `output <expr>` (e.g. `output x`).".to_string()),
                    );
                    return None;
                }
                "yield" if self.starts_expr_after_output_kw() => {
                    self.advance();
                    let val = self.parse_expr();
                    return Some(Spanned::new(
                        Stmt::Yield(val),
                        start.merge(self.prev_span()),
                    ));
                }
                "step" if self.check_kw_at(1, "round") => {
                    self.advance(); // 'step'
                    self.advance(); // 'round'
                    let round = self.parse_expr();
                    if self.eat_kw("with").is_some() {
                        while !self.at_line_end() {
                            self.advance();
                        }
                    }
                    return Some(Spanned::new(
                        Stmt::StepRound { round },
                        start.merge(self.prev_span()),
                    ));
                }
                "time" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    return Some(self.parse_time_stmt(start));
                }
                "bigo" | "big_o" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    return Some(self.parse_bigo_stmt(start));
                }
                "plot" if matches!(self.peek_at(1).kind, TokenKind::LParen) => {
                    self.advance();
                    self.advance();
                    let (_, args) = self.parse_call_args_inner();
                    self.expect(TokenKind::RParen, "')'");
                    return Some(Spanned::new(
                        Stmt::Plot { args },
                        start.merge(self.prev_span()),
                    ));
                }
                _ => {}
            },
            _ => {}
        }

        let expr = self.parse_expr();
        Some(self.finish_expr_stmt(expr, start))
    }

    fn finish_expr_stmt(&mut self, lhs: Spanned<Expr>, start: Span) -> Spanned<Stmt> {
        if self.eat(&TokenKind::Eq).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid assignment target".to_string(),
                    Some(
                        "assignment target must be an identifier, tuple, index, or field"
                            .to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let value = self.parse_expr();
            Spanned::new(
                Stmt::Assign {
                    pattern,
                    ty: None,
                    value,
                },
                start.merge(self.prev_span()),
            )
        } else if let Some(op) = compound_assign_op(&self.peek().kind) {
            self.advance();
            let rhs = self.parse_expr();
            let full_span = start.merge(self.prev_span());
            if !is_valid_place_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid target for compound assignment".to_string(),
                    Some(
                        "compound assignment target must be an identifier, index, or field"
                            .to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs.clone());
            let val_span = lhs.span.merge(rhs.span);
            let value = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                val_span,
            );
            Spanned::new(
                Stmt::Assign {
                    pattern,
                    ty: None,
                    value,
                },
                full_span,
            )
        } else if self.eat(&TokenKind::SampleArrow).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid sampling target".to_string(),
                    Some(
                        "sampling target must be an identifier, tuple, index, or field".to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let dist = self.parse_expr();
            Spanned::new(
                Stmt::Sample { pattern, dist },
                start.merge(self.prev_span()),
            )
        } else if self.eat(&TokenKind::LeftArrow).is_some() {
            if !is_valid_assign_target(&lhs.node) {
                self.error_code_at(
                    "E_SYN_INVALID_ASSIGN_TARGET",
                    lhs.span,
                    "invalid binding target".to_string(),
                    Some(
                        "binding target must be an identifier, tuple, index, or field".to_string(),
                    ),
                );
            }
            let pattern = expr_to_pattern(lhs);
            let from_recv = self.eat(&TokenKind::Recv).is_some();
            let source = self
                .reject_unsupported_quantum_binding()
                .unwrap_or_else(|| self.parse_expr());
            Spanned::new(
                Stmt::Recv {
                    pattern,
                    source,
                    from_recv,
                },
                start.merge(self.prev_span()),
            )
        } else if self.check(&TokenKind::Colon) && self.looks_like_typed_assign() {
            self.advance(); // ':'
            let ty = self.parse_type();
            if self.eat(&TokenKind::Eq).is_some() {
                if !is_valid_assign_target(&lhs.node) {
                    self.error_code_at(
                        "E_SYN_INVALID_ASSIGN_TARGET",
                        lhs.span,
                        "invalid assignment target".to_string(),
                        Some(
                            "assignment target must be an identifier, tuple, index, or field"
                                .to_string(),
                        ),
                    );
                }
                let pattern = expr_to_pattern(lhs);
                let value = self.parse_expr();
                Spanned::new(
                    Stmt::Assign {
                        pattern,
                        ty: Some(ty),
                        value,
                    },
                    start.merge(self.prev_span()),
                )
            } else {
                self.error_at(
                    self.peek().span,
                    "expected '=' after type annotation".to_string(),
                    None,
                );
                Spanned::new(Stmt::Expr(lhs), start.merge(self.prev_span()))
            }
        } else {
            let sp = lhs.span;
            Spanned::new(Stmt::Expr(lhs), sp)
        }
    }

    fn looks_like_typed_assign(&self) -> bool {
        // Scan ahead past type tokens to see if an `=` appears before newline/semicolon.
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RParen | TokenKind::RBracket => depth = depth.saturating_sub(1),
                TokenKind::Eq if depth == 0 => return true,
                TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent | TokenKind::Eof
                    if depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_let_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'let'
        self.eat_kw("mut");
        let pattern = self.parse_pattern();
        let ty = if self.eat(&TokenKind::Colon).is_some() {
            Some(self.parse_type())
        } else {
            None
        };
        if self.eat(&TokenKind::SampleArrow).is_some() {
            let dist = self.parse_expr();
            return Spanned::new(
                Stmt::Sample { pattern, dist },
                start.merge(self.prev_span()),
            );
        }
        if self.eat(&TokenKind::LeftArrow).is_some() {
            let from_recv = self.eat(&TokenKind::Recv).is_some();
            let source = self
                .reject_unsupported_quantum_binding()
                .unwrap_or_else(|| self.parse_expr());
            return Spanned::new(
                Stmt::Recv {
                    pattern,
                    source,
                    from_recv,
                },
                start.merge(self.prev_span()),
            );
        }
        self.expect(TokenKind::Eq, "'='");
        let value = self.parse_expr();
        Spanned::new(
            Stmt::Assign { pattern, ty, value },
            start.merge(self.prev_span()),
        )
    }

    fn parse_optional_abort_msg(&mut self) -> Option<String> {
        if self.eat(&TokenKind::LParen).is_some() {
            let msg = match self.peek().kind.clone() {
                TokenKind::Str(s) => {
                    self.advance();
                    Some(s)
                }
                TokenKind::RParen => None,
                _ => {
                    let tok = self.peek().clone();
                    self.error_at(
                        tok.span,
                        format!(
                            "abort message must be a string literal, found {}",
                            tok.kind.describe()
                        ),
                        Some("Use `abort(\"message\")` or `abort()`.".to_string()),
                    );
                    let _ = self.parse_expr();
                    None
                }
            };
            self.expect(TokenKind::RParen, "')'");
            msg
        } else {
            None
        }
    }

    fn parse_if_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'if'
        let cond = self.parse_expr();
        if self.eat(&TokenKind::Then).is_some() {
            let then_expr = self.parse_expr();
            let then_sp = then_expr.span;
            let else_branch = if self.eat(&TokenKind::Else).is_some() {
                let else_expr = self.parse_expr();
                let esp = else_expr.span;
                Some(vec![Spanned::new(Stmt::Expr(else_expr), esp)])
            } else {
                None
            };
            return Spanned::new(
                Stmt::If {
                    cond,
                    then_branch: vec![Spanned::new(Stmt::Expr(then_expr), then_sp)],
                    else_branch,
                },
                start.merge(self.prev_span()),
            );
        }

        let then_branch = self.parse_stmt_block();
        let has_else = self.check(&TokenKind::Else)
            || (matches!(self.peek().kind, TokenKind::Newline)
                && matches!(self.peek_at(1).kind, TokenKind::Else));
        let else_branch = if has_else {
            self.eat(&TokenKind::Newline);
            self.advance(); // 'else'
            if self.check(&TokenKind::If) {
                let estart = self.peek().span;
                Some(vec![self.parse_if_stmt(estart)])
            } else {
                Some(self.parse_stmt_block())
            }
        } else {
            None
        };
        Spanned::new(
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            },
            start.merge(self.prev_span()),
        )
    }

    fn parse_for_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'for'
        let var = self.parse_pattern();
        self.expect(TokenKind::In, "'in'");
        let iter = self.parse_expr();
        let body = self.parse_stmt_block();
        Spanned::new(
            Stmt::For { var, iter, body },
            start.merge(self.prev_span()),
        )
    }

    fn parse_while_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'while'
        let cond = self.parse_expr();
        let mut expected_iters = None;
        if self.eat(&TokenKind::At).is_some() {
            if self.eat_kw("expected_iters").is_some() && self.eat(&TokenKind::LParen).is_some() {
                expected_iters = Some(self.parse_expr());
                self.expect(TokenKind::RParen, "')'");
            }
        } else if matches!(self.peek().kind, TokenKind::LParen)
            && matches!(self.peek_at(1).kind, TokenKind::At)
        {
            self.advance(); // '('
            self.advance(); // '@'
            if self.eat_kw("expected_iters").is_some() && self.eat(&TokenKind::LParen).is_some() {
                expected_iters = Some(self.parse_expr());
                self.expect(TokenKind::RParen, "')'");
            }
            self.expect(TokenKind::RParen, "')'");
        }
        let body = self.parse_stmt_block();
        Spanned::new(
            Stmt::While {
                cond,
                expected_iters,
                body,
            },
            start.merge(self.prev_span()),
        )
    }

    fn parse_match_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'match'
        let scrutinee = self.parse_expr();
        let mut arms = Vec::new();

        let parse_arm = |p: &mut Parser<'_>| -> (Pattern, Vec<Spanned<Stmt>>) {
            let pat = p.parse_pattern();
            let body = if p.eat(&TokenKind::FatArrow).is_some() {
                if p.check(&TokenKind::LBrace) {
                    p.parse_braced_stmt_block()
                } else {
                    let e = p.parse_expr();
                    let sp = e.span;
                    vec![Spanned::new(Stmt::Expr(e), sp)]
                }
            } else {
                p.parse_stmt_block()
            };
            (pat, body)
        };

        if self.eat(&TokenKind::LBrace).is_some() {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() && !self.nesting_limit_hit {
                arms.push(parse_arm(self));
                if self.eat(&TokenKind::Comma).is_none() {
                    self.eat(&TokenKind::Semicolon);
                }
            }
            self.expect(TokenKind::RBrace, "'}'");
        } else if self.expect(TokenKind::Colon, "':' or '{'").is_some() {
            if self.eat(&TokenKind::Newline).is_some() && self.eat(&TokenKind::Indent).is_some() {
                while !self.check(&TokenKind::Dedent) && !self.is_eof() && !self.nesting_limit_hit {
                    arms.push(parse_arm(self));
                    self.eat(&TokenKind::Comma);
                    self.eat_stmt_end();
                }
                self.eat(&TokenKind::Dedent);
            }
        }
        Spanned::new(
            Stmt::Match { scrutinee, arms },
            start.merge(self.prev_span()),
        )
    }

    fn parse_time_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        self.advance(); // 'time'
        self.advance(); // '('
        let expr = self.parse_expr();
        let mut iters = None;
        let mut device = None;
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RParen) {
                break;
            }
            let arg = self.parse_single_call_arg();
            match arg.name.as_deref() {
                Some("iters") => iters = Some(arg.value),
                Some("device") => {
                    device = Some(match arg.value.node {
                        Expr::Ident(s) => s,
                        Expr::Str(s) => s,
                        _ => self.slice_tokens_text(arg.value.span.start, arg.value.span.end),
                    });
                }
                _ => {}
            }
        }
        self.expect(TokenKind::RParen, "')'");
        Spanned::new(
            Stmt::Time {
                expr,
                iters,
                device,
            },
            start.merge(self.prev_span()),
        )
    }

    fn parse_bigo_stmt(&mut self, start: Span) -> Spanned<Stmt> {
        let kw_tok = self.advance(); // 'bigo' or 'big_o'
        self.advance(); // '('
        if self.check(&TokenKind::RParen) {
            let close_span = self.advance().span;
            let name = match kw_tok.kind {
                TokenKind::Ident(s) => s,
                _ => "big_o".to_string(),
            };
            self.error_at(
                kw_tok.span.merge(close_span),
                format!("`{name}()` requires a target expression"),
                Some(format!("Write `{name}(f, vary = (n: 1..16))`.")),
            );
            return Spanned::new(
                Stmt::BigO {
                    target: Spanned::new(Expr::Ident("<error>".to_string()), kw_tok.span),
                    vary: Vec::new(),
                },
                start.merge(close_span),
            );
        }
        let target = self.parse_expr();
        let mut vary = Vec::new();
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RParen) {
                break;
            }
            if self.check_kw("vary") && matches!(self.peek_at(1).kind, TokenKind::Eq) {
                self.advance(); // 'vary'
                self.advance(); // '='
                if self.eat(&TokenKind::LParen).is_some() {
                    while !self.check(&TokenKind::RParen) && !self.is_eof() {
                        if let Some(vname) = self.expect_ident("vary parameter") {
                            self.expect(TokenKind::Colon, "':'");
                            let range = self.parse_expr();
                            vary.push((vname.node, range));
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen, "')'");
                }
            } else {
                let arg = self.parse_single_call_arg();
                if let Some(n) = arg.name {
                    vary.push((n, arg.value));
                }
            }
        }
        self.expect(TokenKind::RParen, "')'");
        Spanned::new(
            Stmt::BigO { target, vary },
            start.merge(self.prev_span()),
        )
    }

    // ------------------------------------------------------------------
    // Patterns
    // ------------------------------------------------------------------

    fn parse_pattern(&mut self) -> Pattern {
        let span = self.peek().span;
        if !self.enter_nesting(span, "pattern") {
            return Pattern::Wildcard;
        }
        let res = self.parse_pattern_inner();
        self.leave_nesting();
        res
    }

    fn parse_pattern_args(&mut self) -> Vec<Pattern> {
        let mut args = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
            args.push(self.parse_pattern());
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(TokenKind::RParen, "')'");
        args
    }

    fn parse_pattern_inner(&mut self) -> Pattern {
        match self.peek().kind.clone() {
            TokenKind::LParen => {
                self.advance();
                let mut pats = Vec::new();
                while !self.check(&TokenKind::RParen) && !self.is_eof() && !self.nesting_limit_hit {
                    pats.push(self.parse_pattern());
                    if self.eat(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                self.expect(TokenKind::RParen, "')'");
                if pats.len() == 1 {
                    pats.into_iter().next().unwrap()
                } else {
                    Pattern::Tuple(pats)
                }
            }
            TokenKind::Ident(name) => {
                let _ = self.advance().span;
                if name == "_" {
                    Pattern::Wildcard
                } else if self.check(&TokenKind::Dot) {
                    let mut parts = vec![name];
                    while self.eat(&TokenKind::Dot).is_some() {
                        if let Some(seg) = self.eat_field_name() {
                            parts.push(seg.node);
                        } else {
                            let tok = self.peek().clone();
                            self.error_at(
                                tok.span,
                                format!(
                                    "expected field or variant name after '.', found {}",
                                    tok.kind.describe()
                                ),
                                None,
                            );
                            break;
                        }
                    }
                    if self.eat(&TokenKind::LParen).is_some() {
                        let args = self.parse_pattern_args();
                        Pattern::Constructor {
                            name: parts.join("."),
                            args,
                        }
                    } else {
                        let field = parts.pop().unwrap_or_default();
                        let base = parts.join(".");
                        Pattern::Field { base, field }
                    }
                } else if self.eat(&TokenKind::LParen).is_some() {
                    let args = self.parse_pattern_args();
                    Pattern::Constructor { name, args }
                } else if self.eat(&TokenKind::LBracket).is_some() {
                    let index = self.parse_expr();
                    self.expect(TokenKind::RBracket, "']'");
                    Pattern::Index {
                        base: name,
                        index: Box::new(index),
                    }
                } else {
                    Pattern::Ident(name)
                }
            }
            TokenKind::Int { .. }
            | TokenKind::Float { .. }
            | TokenKind::Str(_)
            | TokenKind::HexBytes(_)
            | TokenKind::True
            | TokenKind::False
            | TokenKind::Minus => {
                let lit = self.parse_expr_bp(26);
                Pattern::Literal(Box::new(lit))
            }
            _ => {
                let tok = self.advance();
                self.error_at(
                    tok.span,
                    format!("expected pattern, found {}", tok.kind.describe()),
                    None,
                );
                Pattern::Wildcard
            }
        }
    }

    // ------------------------------------------------------------------
    // Expressions (Pratt parser matching grammar-and-proof-dsl.md §2.3)
    // ------------------------------------------------------------------

    fn parse_expr(&mut self) -> Spanned<Expr> {
        self.parse_expr_bp(0)
    }

    fn parse_expr_bp(&mut self, min_bp: u8) -> Spanned<Expr> {
        let span = self.peek().span;
        if !self.enter_nesting(span, "expression") {
            return Spanned::new(Expr::Ident("<error>".to_string()), span);
        }
        let res = self.parse_expr_bp_inner(min_bp);
        self.leave_nesting();
        res
    }

    fn parse_expr_bp_inner(&mut self, min_bp: u8) -> Spanned<Expr> {
        let mut lhs = self.parse_prefix();

        loop {
            if self.nesting_limit_hit {
                break;
            }
            // Avoid merging separate statements across lines inside `{ ... }` braced blocks
            // when the next token begins a new line.
            if self.in_braced_block && self.peek().span.line > lhs.span.line {
                // Only continue if next token is a non-ambiguous infix symbol? Inside `{}`
                // statements are line- or `;`-separated, so stop at line breaks.
                break;
            }

            if self.stop_before_pipe_loss && self.is_pipe_loss_at(0) {
                break;
            }
            if self.stop_before_by
                && (self.check_kw("by") || self.check_kw("using"))
            {
                break;
            }
            if let Some(ref close_kind) = self.stop_before_comp_close {
                if matches!(self.peek().kind, TokenKind::Pipe)
                    && self.is_comprehension_bar(close_kind)
                {
                    break;
                }
            }

            // Pipe operator `|>` (left-associative, bp (8, 9), strictly above comparisons and below BitOr).
            if matches!(self.peek().kind, TokenKind::PipeGt) {
                if 8 < min_bp {
                    break;
                }
                self.advance();
                lhs = self.parse_pipe_rhs(lhs);
                continue;
            }

            // Range operators `..` and `..=` (prec 7, non-assoc).
            if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                if 7 < min_bp {
                    break;
                }
                let op_tok = self.advance();
                let inclusive = matches!(op_tok.kind, TokenKind::DotDotEq);
                let rhs = self.parse_expr_bp(8);
                let span = lhs.span.merge(rhs.span);
                lhs = Spanned::new(
                    Expr::Range {
                        start: Box::new(lhs),
                        end: Box::new(rhs),
                        inclusive,
                    },
                    span,
                );
                continue;
            }

            // Contextual `realizes` infix operator (for `claim: Proto realizes Func`).
            if self.check_kw("realizes")
                && !matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
            {
                if 1 < min_bp {
                    break;
                }
                self.advance();
                let rhs = self.parse_expr_bp(2);
                let span = lhs.span.merge(rhs.span);
                lhs = Spanned::new(
                    Expr::Realizes {
                        proto: Box::new(lhs),
                        func: Box::new(rhs),
                    },
                    span,
                );
                continue;
            }

            // Contextual `indiff` infix operator (for `claim: Construction indiff IdealPrimitive using Sim`).
            if self.check_kw("indiff")
                && !matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon)
            {
                if 1 < min_bp {
                    break;
                }
                self.advance();
                let prev_by = self.stop_before_by;
                self.stop_before_by = true;
                let ideal = self.parse_expr_bp(2);
                self.stop_before_by = prev_by;
                let simulator = if self.eat_kw("using").is_some() {
                    Some(Box::new(self.parse_expr_bp(2)))
                } else {
                    None
                };
                let end_span = simulator.as_ref().map(|s| s.span).unwrap_or(ideal.span);
                let span = lhs.span.merge(end_span);
                lhs = Spanned::new(
                    Expr::Indiff {
                        construction: Box::new(lhs),
                        ideal: Box::new(ideal),
                        simulator,
                    },
                    span,
                );
                continue;
            }

            let Some((op, l_bp, r_bp)) = self.infix_op() else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            self.advance();
            let rhs = self.parse_expr_bp(r_bp);
            let span = lhs.span.merge(rhs.span);
            lhs = Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            );
        }

        lhs
    }

    /// Returns `(BinOp, l_bp, r_bp)` scaled by 2 relative to the spec table.
    fn infix_op(&self) -> Option<(BinOp, u8, u8)> {
        match &self.peek().kind {
            TokenKind::Iff => Some((BinOp::Iff, 1, 1)),
            TokenKind::Implies => Some((BinOp::Implies, 1, 1)),
            TokenKind::Or => Some((BinOp::Or, 2, 3)),
            TokenKind::And | TokenKind::AmpAmp => Some((BinOp::And, 4, 5)),
            TokenKind::EqEq => Some((BinOp::Eq, 6, 7)),
            TokenKind::NotEq => Some((BinOp::Ne, 6, 7)),
            TokenKind::Lt => Some((BinOp::Lt, 6, 7)),
            TokenKind::Le => Some((BinOp::Le, 6, 7)),
            TokenKind::Gt => Some((BinOp::Gt, 6, 7)),
            TokenKind::Ge => Some((BinOp::Ge, 6, 7)),
            TokenKind::In => Some((BinOp::In, 6, 7)),
            TokenKind::Indist => Some((BinOp::Indist, 6, 7)),
            TokenKind::IndistComp => Some((BinOp::IndistComp, 6, 7)),
            TokenKind::IndistStat => Some((BinOp::IndistStat, 6, 7)),
            TokenKind::IndistPerf => Some((BinOp::IndistPerf, 6, 7)),
            TokenKind::Pipe => Some((BinOp::BitOr, 10, 11)),
            TokenKind::Xor => Some((BinOp::Xor, 12, 13)),
            TokenKind::Amp => Some((BinOp::BitAnd, 14, 15)),
            TokenKind::PipePipe => Some((BinOp::Concat, 16, 17)),
            TokenKind::RotL => Some((BinOp::RotL, 18, 19)),
            TokenKind::RotR => Some((BinOp::RotR, 18, 19)),
            TokenKind::Shl => Some((BinOp::Shl, 18, 19)),
            TokenKind::Shr => Some((BinOp::Shr, 18, 19)),
            TokenKind::Plus => Some((BinOp::Add, 20, 21)),
            TokenKind::Minus => Some((BinOp::Sub, 20, 21)),
            TokenKind::Star => Some((BinOp::Mul, 22, 23)),
            TokenKind::Slash => Some((BinOp::Div, 22, 23)),
            TokenKind::Percent => Some((BinOp::Mod, 22, 23)),
            TokenKind::SeqComp => Some((BinOp::After, 24, 25)),
            TokenKind::Caret => Some((BinOp::Pow, 26, 26)), // right-associative!
            TokenKind::Ident(s) => {
                // Contextual binary operators: never consume when starting an assignment `op =`.
                if matches!(self.peek_at(1).kind, TokenKind::Eq | TokenKind::Colon) {
                    return None;
                }
                match s.as_str() {
                    "inter" => Some((BinOp::Inter, 17, 18)),
                    "union" => Some((BinOp::Union, 16, 17)),
                    "clmul" => Some((BinOp::ClMul, 22, 23)),
                    "tensor" => Some((BinOp::Tensor, 24, 25)),
                    "after" => Some((BinOp::After, 24, 25)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn parse_pipe_rhs(&mut self, lhs: Spanned<Expr>) -> Spanned<Expr> {
        let binop = match &self.peek().kind {
            TokenKind::Xor if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::Xor),
            TokenKind::And if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::And),
            TokenKind::Or if matches!(self.peek_at(1).kind, TokenKind::LParen) => Some(BinOp::Or),
            _ => None,
        };
        if let Some(op) = binop {
            self.advance(); // 'xor' / 'and' / 'or'
            self.advance(); // '('
            let prev_comp = self.stop_before_comp_close.take();
            let arg = self.parse_expr();
            self.stop_before_comp_close = prev_comp;
            let end = self
                .expect(TokenKind::RParen, "')'")
                .map(|t| t.span)
                .unwrap_or(arg.span);
            let span = lhs.span.merge(end);
            return Spanned::new(
                Expr::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(arg),
                },
                span,
            );
        }

        let rhs = self.parse_expr_bp(9);
        let span = lhs.span.merge(rhs.span);
        match rhs.node {
            Expr::Call {
                callee,
                using,
                mut args,
            } => {
                args.insert(
                    0,
                    CallArg {
                        name: None,
                        value: lhs,
                    },
                );
                Spanned::new(Expr::Call { callee, using, args }, span)
            }
            _ => Spanned::new(
                Expr::Call {
                    callee: Box::new(rhs),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: lhs,
                    }],
                },
                span,
            ),
        }
    }

    fn parse_prefix(&mut self) -> Spanned<Expr> {
        let tok = self.peek().clone();
        let mut expr = match tok.kind {
            TokenKind::Minus => {
                self.advance();
                let inner = self.parse_expr_bp(25);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::Tilde => {
                self.advance();
                let inner = self.parse_expr_bp(25);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::BitNot,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::Not | TokenKind::Bang => {
                self.advance();
                let inner = self.parse_expr_bp(5);
                let span = tok.span.merge(inner.span);
                Spanned::new(
                    Expr::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(inner),
                    },
                    span,
                )
            }
            TokenKind::SampleArrow => {
                self.advance();
                // Parse strictly above BitOr (bp 10) so a trailing comprehension `|` is not swallowed.
                let inner = self.parse_expr_bp(11);
                let span = tok.span.merge(inner.span);
                Spanned::new(Expr::InlineSample(Box::new(inner)), span)
            }
            TokenKind::Pipe => {
                self.advance();
                // Parse strictly above BitOr (bp 10) so the closing '|' is not swallowed.
                let inner = self.parse_expr_bp(11);
                let end = self
                    .expect(TokenKind::Pipe, "'|'")
                    .map(|t| t.span)
                    .unwrap_or(inner.span);
                Spanned::new(Expr::Card(Box::new(inner)), tok.span.merge(end))
            }
            TokenKind::If => {
                self.advance();
                let cond = self.parse_expr();
                self.expect(TokenKind::Then, "'then'");
                let then_expr = self.parse_expr();
                self.expect(TokenKind::Else, "'else'");
                let else_expr = self.parse_expr();
                let span = tok.span.merge(else_expr.span);
                Spanned::new(
                    Expr::IfExpr {
                        cond: Box::new(cond),
                        then_expr: Box::new(then_expr),
                        else_expr: Box::new(else_expr),
                    },
                    span,
                )
            }
            TokenKind::Int { raw, radix } => {
                self.advance();
                // Check for explicit bitvector width suffix like `0x1b:8`, `0b10110:5`, or `255:8` (contiguous, no spaces).
                if matches!(self.peek().kind, TokenKind::Colon)
                    && self.peek().span.start == tok.span.end
                    && matches!(self.peek_at(1).kind, TokenKind::Int { radix: 10, .. })
                    && self.peek_at(1).span.start == self.peek().span.end
                {
                    self.advance(); // ':'
                    let wtok = self.advance();
                    let width = match wtok.kind {
                        TokenKind::Int { ref raw, .. } => raw.parse::<usize>().ok(),
                        _ => None,
                    };
                    Spanned::new(
                        Expr::Bits { raw, width },
                        tok.span.merge(wtok.span),
                    )
                } else {
                    Spanned::new(parse_int_expr(&raw, radix), tok.span)
                }
            }
            TokenKind::Float { value, .. } => {
                self.advance();
                Spanned::new(Expr::Float(value), tok.span)
            }
            TokenKind::True => {
                self.advance();
                Spanned::new(Expr::Bool(true), tok.span)
            }
            TokenKind::False => {
                self.advance();
                Spanned::new(Expr::Bool(false), tok.span)
            }
            TokenKind::Str(s) => {
                self.advance();
                Spanned::new(Expr::Str(s), tok.span)
            }
            TokenKind::HexBytes(bs) => {
                self.advance();
                Spanned::new(Expr::HexBytes(bs), tok.span)
            }
            TokenKind::Ident(ref s) if s == "Pr" && matches!(self.peek_at(1).kind, TokenKind::LBracket) => {
                self.advance(); // 'Pr'
                self.advance(); // '['
                let inner = self.parse_expr();
                let end = self
                    .expect(TokenKind::RBracket, "']'")
                    .map(|t| t.span)
                    .unwrap_or(inner.span);
                Spanned::new(Expr::Prob(Box::new(inner)), tok.span.merge(end))
            }
            TokenKind::Ident(name) => {
                self.advance();
                if matches!(self.peek().kind, TokenKind::FatArrow) {
                    self.advance(); // '=>'
                    let body = self.parse_lambda_body();
                    let end = self.prev_span();
                    Spanned::new(
                        Expr::Lambda {
                            params: vec![Param {
                                name,
                                ty: None,
                                default: None,
                                is_secparam: false,
                                is_const: false,
                            }],
                            body,
                        },
                        tok.span.merge(end),
                    )
                } else {
                    Spanned::new(Expr::Ident(name), tok.span)
                }
            }
            TokenKind::LParen => {
                if self.is_lambda_paren() {
                    self.parse_lambda_expr()
                } else {
                    self.advance(); // '('
                    let prev_comp = self.stop_before_comp_close.take();
                    let out = if self.check(&TokenKind::RParen) {
                        let end = self.advance().span;
                        Spanned::new(Expr::Tuple(Vec::new()), tok.span.merge(end))
                    } else {
                        let first = self.parse_expr();
                        if self.eat(&TokenKind::Comma).is_some() {
                            let mut elems = vec![first];
                            while !self.check(&TokenKind::RParen) && !self.is_eof() {
                                elems.push(self.parse_expr());
                                if self.eat(&TokenKind::Comma).is_none() {
                                    break;
                                }
                            }
                            let end = self
                                .expect(TokenKind::RParen, "')'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            Spanned::new(Expr::Tuple(elems), tok.span.merge(end))
                        } else {
                            let end = self
                                .expect(TokenKind::RParen, "')'")
                                .map(|t| t.span)
                                .unwrap_or(first.span);
                            Spanned::new(first.node, tok.span.merge(end))
                        }
                    };
                    self.stop_before_comp_close = prev_comp;
                    out
                }
            }
            TokenKind::LBracket => self.parse_list_or_comp(),
            TokenKind::LBrace => self.parse_brace_expr(),
            TokenKind::Forall | TokenKind::Exists => {
                let kw = if matches!(tok.kind, TokenKind::Forall) {
                    "forall"
                } else {
                    "exists"
                };
                self.advance();
                self.error_code_at(
                    "E_SYN_UNSUPPORTED_QUANTIFIER",
                    tok.span,
                    format!(
                        "quantifier '{kw}' is reserved and not yet supported inside expressions or claim headers"
                    ),
                    Some(
                        "Express universally quantified claims using parameterized lemma/theorem arguments (e.g. `lemma foo(x: T): claim: ...`) or a `property` block."
                            .to_string(),
                    ),
                );
                while !self.is_eof()
                    && !matches!(
                        self.peek().kind,
                        TokenKind::Newline
                            | TokenKind::Semicolon
                            | TokenKind::Dedent
                            | TokenKind::RParen
                            | TokenKind::RBracket
                            | TokenKind::RBrace
                    )
                {
                    self.advance();
                }
                Spanned::new(Expr::Ident("<error>".to_string()), tok.span)
            }
            _ => {
                self.advance();
                self.error_at(
                    tok.span,
                    format!("expected expression, found {}", tok.kind.describe()),
                    None,
                );
                Spanned::new(Expr::Ident("<error>".to_string()), tok.span)
            }
        };

        // Postfix chain: calls, indexing, slicing, field access.
        loop {
            if self.nesting_limit_hit {
                break;
            }
            if self.in_braced_block && self.peek().span.line > expr.span.line {
                break;
            }
            match self.peek().kind {
                TokenKind::LParen => {
                    // Leave `(@ expected_iters(...))` for `while` headers instead of parsing as a call.
                    if matches!(self.peek_at(1).kind, TokenKind::At) {
                        break;
                    }
                    self.advance();
                    let (using, args) = self.parse_call_args_inner();
                    let mut end = self
                        .expect(TokenKind::RParen, "')'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());

                    // Support `PSI_CA(using H = SHA256)(S.InitSet = ..., ...)` as a single Call node.
                    let mut final_args = if !using.is_empty()
                        && args.is_empty()
                        && matches!(self.peek().kind, TokenKind::LParen)
                    {
                        self.advance();
                        let (_, more_args) = self.parse_call_args_inner();
                        end = self
                            .expect(TokenKind::RParen, "')'")
                            .map(|t| t.span)
                            .unwrap_or_else(|| self.prev_span());
                        more_args
                    } else {
                        args
                    };

                    // Fold GF(2)[X] polynomial literal in second argument of `GF(2^n, poly)` into its bitmask.
                    if matches!(&expr.node, Expr::Ident(name) if name == "GF")
                        && final_args.len() == 2
                        && final_args[1].name.is_none()
                    {
                        if let Some(mask) = fold_gf2_poly(&final_args[1].value.node) {
                            final_args[1].value.node = Expr::Int(mask as i128);
                        }
                    }

                    let span = expr.span.merge(end);
                    expr = Spanned::new(
                        Expr::Call {
                            callee: Box::new(expr),
                            using,
                            args: final_args,
                        },
                        span,
                    );
                }
                TokenKind::LBracket => {
                    // Leave inline attribute brackets like `[seed = 0xC0FFEE]` for enclosing decls.
                    if self.looks_like_named_attr_bracket() {
                        break;
                    }
                    self.advance();
                    let prev_comp = self.stop_before_comp_close.take();
                    if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                        self.advance();
                        let end_idx = if self.check(&TokenKind::RBracket) {
                            None
                        } else {
                            Some(Box::new(self.parse_expr_bp(8)))
                        };
                        let close = self
                            .expect(TokenKind::RBracket, "']'")
                            .map(|t| t.span)
                            .unwrap_or_else(|| self.prev_span());
                        let span = expr.span.merge(close);
                        expr = Spanned::new(
                            Expr::Slice {
                                base: Box::new(expr),
                                start: None,
                                end: end_idx,
                            },
                            span,
                        );
                    } else {
                        let first = self.parse_expr_bp(8);
                        if matches!(self.peek().kind, TokenKind::Colon) {
                            // EVL-10: explicit bit-range syntax `a[i : w]` (start bit i, width w bits).
                            self.advance();
                            let width = self.parse_expr_bp(8);
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            let name_span = Span::new(span.start, span.start + 11, span.line, span.col);
                            expr = Spanned::new(
                                Expr::Call {
                                    callee: Box::new(Spanned::new(
                                        Expr::Ident("__bit_slice".to_string()),
                                        name_span,
                                    )),
                                    using: Vec::new(),
                                    args: vec![
                                        CallArg {
                                            name: None,
                                            value: expr,
                                        },
                                        CallArg {
                                            name: None,
                                            value: first,
                                        },
                                        CallArg {
                                            name: None,
                                            value: width,
                                        },
                                    ],
                                },
                                span,
                            );
                        } else if matches!(self.peek().kind, TokenKind::DotDot | TokenKind::DotDotEq) {
                            self.advance();
                            let end_idx = if self.check(&TokenKind::RBracket) {
                                None
                            } else {
                                Some(Box::new(self.parse_expr_bp(8)))
                            };
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            expr = Spanned::new(
                                Expr::Slice {
                                    base: Box::new(expr),
                                    start: Some(Box::new(first)),
                                    end: end_idx,
                                },
                                span,
                            );
                        } else if let Expr::Bits { raw, width: Some(w) } = &first.node {
                            // EVL-10: no-space `a[0:8]` was lexed/parsed as a width-8
                            // bit literal starting at 0; interpret it as the explicit
                            // bit-range `a[0 : 8]` (start bit 0, width 8).
                            let start = Spanned::new(
                                Expr::Bits {
                                    raw: raw.clone(),
                                    width: None,
                                },
                                first.span,
                            );
                            let width_expr = Spanned::new(Expr::Int(*w as i128), first.span);
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            let name_span = Span::new(span.start, span.start + 11, span.line, span.col);
                            expr = Spanned::new(
                                Expr::Call {
                                    callee: Box::new(Spanned::new(
                                        Expr::Ident("__bit_slice".to_string()),
                                        name_span,
                                    )),
                                    using: Vec::new(),
                                    args: vec![
                                        CallArg { name: None, value: expr },
                                        CallArg { name: None, value: start },
                                        CallArg { name: None, value: width_expr },
                                    ],
                                },
                                span,
                            );
                        } else {
                            let close = self
                                .expect(TokenKind::RBracket, "']'")
                                .map(|t| t.span)
                                .unwrap_or_else(|| self.prev_span());
                            let span = expr.span.merge(close);
                            expr = Spanned::new(
                                Expr::Index {
                                    base: Box::new(expr),
                                    index: Box::new(first),
                                },
                                span,
                            );
                        }
                    }
                    self.stop_before_comp_close = prev_comp;
                }
                TokenKind::Dot => {
                    self.advance();
                    if let Some(field) = self.eat_field_name() {
                        let span = expr.span.merge(field.span);
                        expr = Spanned::new(
                            Expr::Field {
                                base: Box::new(expr),
                                field: field.node,
                            },
                            span,
                        );
                    } else {
                        let tok = self.peek().clone();
                        self.error_at(
                            tok.span,
                            format!("expected field name after '.', found {}", tok.kind.describe()),
                            None,
                        );
                        break;
                    }
                }
                TokenKind::LBrace
                    if matches!(&expr.node, Expr::Ident(n) if n.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
                        && matches!(self.peek_at(1).kind, TokenKind::Ident(_))
                        && matches!(self.peek_at(2).kind, TokenKind::Colon) =>
                {
                    self.advance(); // '{'
                    let mut args = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                        if let Some(field) = self.eat_field_name() {
                            self.expect(TokenKind::Colon, "':'");
                            let value = self.parse_expr();
                            args.push(CallArg {
                                name: Some(field.node),
                                value,
                            });
                        } else {
                            break;
                        }
                        if self.eat(&TokenKind::Comma).is_none() {
                            break;
                        }
                    }
                    let close = self
                        .expect(TokenKind::RBrace, "'}'")
                        .map(|t| t.span)
                        .unwrap_or_else(|| self.prev_span());
                    let span = expr.span.merge(close);
                    expr = Spanned::new(
                        Expr::Call {
                            callee: Box::new(expr),
                            using: Vec::new(),
                            args,
                        },
                        span,
                    );
                }
                TokenKind::Caret if self.is_postfix_inv() => {
                    self.advance(); // '^'
                    self.advance(); // '-'
                    let one_tok = self.advance(); // '1'
                    let span = expr.span.merge(one_tok.span);
                    expr = Spanned::new(
                        Expr::Unary {
                            op: UnaryOp::Inv,
                            expr: Box::new(expr),
                        },
                        span,
                    );
                }
                _ => break,
            }
        }

        expr
    }

    /// Recognizes the exact 3-token postfix inverse sequence `^ - 1` (decimal `1`, not a
    /// `:width` bit literal) at postfix precedence (Spec 13 D7 / Spec 14 SYN-23).
    fn is_postfix_inv(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Caret)
            || !matches!(self.peek_at(1).kind, TokenKind::Minus)
        {
            return false;
        }
        let one_tok = self.peek_at(2);
        if !matches!(&one_tok.kind, TokenKind::Int { raw, radix: 10 } if raw == "1") {
            return false;
        }
        let is_bit_width = matches!(self.peek_at(3).kind, TokenKind::Colon)
            && self.peek_at(3).span.start == one_tok.span.end
            && matches!(self.peek_at(4).kind, TokenKind::Int { radix: 10, .. })
            && self.peek_at(4).span.start == self.peek_at(3).span.end;
        !is_bit_width
    }

    fn is_lambda_paren(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::LParen) {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            match self.peek_at(i).kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_at(i + 1).kind, TokenKind::FatArrow);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_lambda_expr(&mut self) -> Spanned<Expr> {
        let start = self.peek().span;
        let params = self.parse_param_list();
        self.expect(TokenKind::FatArrow, "'=>'");
        let body = self.parse_lambda_body();
        let end = self.prev_span();
        Spanned::new(Expr::Lambda { params, body }, start.merge(end))
    }

    fn parse_lambda_body(&mut self) -> LambdaBody {
        if self.check(&TokenKind::Colon) {
            let colon_span = self.peek().span;
            let errs_before = self.errors.len();
            let body = self.parse_stmt_block();
            if body.is_empty() && self.errors.len() == errs_before {
                self.error_at(
                    colon_span.merge(self.prev_span()),
                    "lambda block body cannot be empty".to_string(),
                    Some("Add at least one statement or expression to the lambda body.".to_string()),
                );
            }
            LambdaBody::Block(body)
        } else if self.check(&TokenKind::LBrace) && self.looks_like_lambda_block() {
            LambdaBody::Block(self.parse_braced_stmt_block())
        } else {
            LambdaBody::Expr(Box::new(self.parse_expr()))
        }
    }

    fn looks_like_lambda_block(&self) -> bool {
        // Distinguish `(x) => { a: 1 }` / `{ a, b }` (map/set) from `(x) => { stmts }` (block).
        if matches!(self.peek_at(1).kind, TokenKind::RBrace) {
            return true;
        }
        let mut depth = 0usize;
        let mut i = 1usize;
        let mut has_colon = false;
        let mut has_comma = false;
        let mut has_semi = false;
        let mut has_assign = false;
        while self.pos + i < self.tokens.len() {
            match &self.peek_at(i).kind {
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace if depth == 0 => break,
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => depth -= 1,
                TokenKind::Semicolon if depth == 0 => {
                    has_semi = true;
                    break;
                }
                TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::PercentEq
                | TokenKind::XorEq
                | TokenKind::AmpEq
                | TokenKind::PipeEq
                | TokenKind::ShlEq
                | TokenKind::ShrEq
                | TokenKind::SampleArrow
                | TokenKind::LeftArrow
                    if depth == 0 =>
                {
                    has_assign = true;
                    break;
                }
                TokenKind::Colon if depth == 0 => has_colon = true,
                TokenKind::Comma if depth == 0 => has_comma = true,
                TokenKind::Eof => break,
                _ => {}
            }
            i += 1;
        }
        if has_semi || has_assign {
            return true;
        }
        if has_colon || has_comma {
            return false;
        }
        true
    }

    /// Scans forward from a `|` token inside `[...]` or `{...}` to see whether
    /// it separates a comprehension element from `<pattern> in <iter>`.
    /// Detect a second `| pattern in ...` generator in a comprehension and return its span.
    fn extra_comprehension_generator_span(&self, close_kind: &TokenKind) -> Option<Span> {
        let close_disc = std::mem::discriminant(close_kind);
        let mut depth = 0usize;
        let mut i = 0usize;
        while self.pos + i < self.tokens.len() {
            let k = &self.peek_at(i).kind;
            match k {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return None;
                    }
                    depth -= 1;
                }
                TokenKind::Eof => return None,
                TokenKind::Pipe if depth == 0 => {
                    let pipe_span = self.peek_at(i).span;
                    let mut j = i + 1;
                    let mut inner_depth = 0usize;
                    while self.pos + j < self.tokens.len() {
                        match &self.peek_at(j).kind {
                            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                                inner_depth += 1;
                            }
                            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                                if inner_depth == 0 {
                                    break;
                                }
                                inner_depth -= 1;
                            }
                            TokenKind::In if inner_depth == 0 => return Some(pipe_span),
                            TokenKind::Eof => break,
                            _ => {}
                        }
                        j += 1;
                    }
                }
                _ => {}
            }
            if depth == 0 && std::mem::discriminant(k) == close_disc {
                return None;
            }
            i += 1;
        }
        None
    }

    /// Reject the parsed-but-semantically-unimplemented quantum binding forms
    /// `<- query`, `<- measure`, and `<- measure_proj` with an explicit diagnostic.
    fn reject_unsupported_quantum_binding(&mut self) -> Option<Spanned<Expr>> {
        let tok = self.peek().clone();
        let kw = match &tok.kind {
            TokenKind::Ident(s)
                if matches!(s.as_str(), "query" | "measure" | "measure_proj") =>
            {
                s.clone()
            }
            _ => return None,
        };
        self.error_at(
            tok.span,
            format!(
                "unsupported quantum binding `<- {kw}`: `{kw}` has no runtime/evaluator semantics"
            ),
            Some(
                "Use the implemented `q_measure(...)` / measurement functions, or remove this unsupported form."
                    .to_string(),
            ),
        );
        let mut depth = 0i32;
        while !self.is_eof() {
            match &self.peek().kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                    depth += 1;
                    self.advance();
                }
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    self.advance();
                }
                TokenKind::Newline | TokenKind::Semicolon | TokenKind::Dedent if depth == 0 => {
                    break;
                }
                _ => {
                    self.advance();
                }
            }
        }
        Some(Spanned::new(
            Expr::Ident("<unsupported-quantum>".to_string()),
            tok.span,
        ))
    }

    fn is_comprehension_bar(&self, close_kind: &TokenKind) -> bool {
        if !matches!(self.peek().kind, TokenKind::Pipe) {
            return false;
        }
        let close_disc = std::mem::discriminant(close_kind);
        let mut depth = 0usize;
        let mut i = 1usize;
        while self.pos + i < self.tokens.len() {
            let k = &self.peek_at(i).kind;
            if depth == 0 && std::mem::discriminant(k) == close_disc {
                return false;
            }
            match k {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                }
                TokenKind::In if depth == 0 => return true,
                TokenKind::Comma if depth == 0 => return false,
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_list_or_comp(&mut self) -> Spanned<Expr> {
        let prev_comp = self.stop_before_comp_close.take();
        let out = self.parse_list_or_comp_inner();
        self.stop_before_comp_close = prev_comp;
        out
    }

    fn parse_list_or_comp_inner(&mut self) -> Spanned<Expr> {
        let start = self.advance().span; // '['
        if self.check(&TokenKind::RBracket) {
            let end = self.advance().span;
            return Spanned::new(Expr::List(Vec::new()), start.merge(end));
        }

        // Parse element expression; stop before `|` if it is a comprehension separator.
        let elem = self.parse_expr_stopping_at_comp(&TokenKind::RBracket);
        if self.is_comprehension_bar(&TokenKind::RBracket) {
            self.advance(); // '|'
            let var = self.parse_pattern();
            self.expect(TokenKind::In, "'in'");
            if let Some(span) = self.extra_comprehension_generator_span(&TokenKind::RBracket) {
                self.error_at(
                    span,
                    "multiple generators in a comprehension are not supported".to_string(),
                    Some("Use nested comprehensions or an explicit loop.".to_string()),
                );
            }
            let iter = self.parse_expr();
            let filter = if self.eat(&TokenKind::Comma).is_some()
                || self.eat(&TokenKind::If).is_some()
            {
                Some(Box::new(self.parse_expr()))
            } else {
                None
            };
            let end = self
                .expect(TokenKind::RBracket, "']'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(
                Expr::ListComp {
                    elem: Box::new(elem),
                    var,
                    iter: Box::new(iter),
                    filter,
                },
                start.merge(end),
            );
        }

        let mut elems = vec![elem];
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RBracket) {
                break;
            }
            elems.push(self.parse_expr());
        }
        let end = self
            .expect(TokenKind::RBracket, "']'")
            .map(|t| t.span)
            .unwrap_or_else(|| self.prev_span());
        Spanned::new(Expr::List(elems), start.merge(end))
    }

    fn parse_brace_expr(&mut self) -> Spanned<Expr> {
        let prev_comp = self.stop_before_comp_close.take();
        let out = self.parse_brace_expr_inner();
        self.stop_before_comp_close = prev_comp;
        out
    }

    fn parse_brace_expr_inner(&mut self) -> Spanned<Expr> {
        let start = self.advance().span; // '{'
        if self.check(&TokenKind::RBrace) {
            let end = self.advance().span;
            return Spanned::new(Expr::Set(Vec::new()), start.merge(end));
        }

        let first = self.parse_expr_stopping_at_comp(&TokenKind::RBrace);
        if self.is_comprehension_bar(&TokenKind::RBrace) {
            self.advance(); // '|'
            let var = self.parse_pattern();
            self.expect(TokenKind::In, "'in'");
            if let Some(span) = self.extra_comprehension_generator_span(&TokenKind::RBrace) {
                self.error_at(
                    span,
                    "multiple generators in a comprehension are not supported".to_string(),
                    Some("Use nested comprehensions or an explicit loop.".to_string()),
                );
            }
            let iter = self.parse_expr();
            let filter = if self.eat(&TokenKind::Comma).is_some()
                || self.eat(&TokenKind::If).is_some()
            {
                Some(Box::new(self.parse_expr()))
            } else {
                None
            };
            let end = self
                .expect(TokenKind::RBrace, "'}'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(
                Expr::SetComp {
                    elem: Box::new(first),
                    var,
                    iter: Box::new(iter),
                    filter,
                },
                start.merge(end),
            );
        }

        if self.eat(&TokenKind::Colon).is_some() {
            let val = self.parse_expr();
            let mut pairs = vec![(first, val)];
            while self.eat(&TokenKind::Comma).is_some() {
                if self.check(&TokenKind::RBrace) {
                    break;
                }
                let k = self.parse_expr();
                self.expect(TokenKind::Colon, "':'");
                let v = self.parse_expr();
                pairs.push((k, v));
            }
            let end = self
                .expect(TokenKind::RBrace, "'}'")
                .map(|t| t.span)
                .unwrap_or_else(|| self.prev_span());
            return Spanned::new(Expr::Map(pairs), start.merge(end));
        }

        let mut elems = vec![first];
        while self.eat(&TokenKind::Comma).is_some() {
            if self.check(&TokenKind::RBrace) {
                break;
            }
            elems.push(self.parse_expr());
        }
        let end = self
            .expect(TokenKind::RBrace, "'}'")
            .map(|t| t.span)
            .unwrap_or_else(|| self.prev_span());
        Spanned::new(Expr::Set(elems), start.merge(end))
    }

    fn parse_expr_stopping_at_comp(&mut self, close_kind: &TokenKind) -> Spanned<Expr> {
        let prev = self.stop_before_comp_close.replace(close_kind.clone());
        let expr = self.parse_expr();
        self.stop_before_comp_close = prev;
        expr
    }

    fn parse_call_args_inner(&mut self) -> (Vec<(String, Spanned<Expr>)>, Vec<CallArg>) {
        let prev_comp = self.stop_before_comp_close.take();
        let mut using = Vec::new();
        let mut args = Vec::new();

        if self.check_kw("using") && self.is_ident_at(1) && matches!(self.peek_at(2).kind, TokenKind::Eq) {
            self.advance(); // 'using'
            let mut seen_using: Vec<String> = Vec::new();
            loop {
                if let Some(id) = self.expect_ident("override name") {
                    if seen_using.iter().any(|n| n == &id.node) {
                        self.error_at(
                            id.span,
                            format!("duplicate `using` override `{}`", id.node),
                            Some("Specify each `using` override at most once.".to_string()),
                        );
                    } else {
                        seen_using.push(id.node.clone());
                    }
                    self.expect(TokenKind::Eq, "'='");
                    let val = self.parse_expr();
                    using.push((id.node, val));
                } else {
                    break;
                }
                if self.eat(&TokenKind::Comma).is_some() {
                    if self.is_ident_at(0) && matches!(self.peek_at(1).kind, TokenKind::Eq) {
                        continue;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }
            if !self.check(&TokenKind::RParen) {
                let tok = self.peek().clone();
                self.error_at(
                    tok.span,
                    "`using` overrides cannot be combined with arguments in the same call parentheses"
                        .to_string(),
                    Some(
                        "Put `using` in its own call group, e.g. `f(using H = SHA256)(x = 1)`."
                            .to_string(),
                    ),
                );
            }
        }

        let mut seen_named: Vec<String> = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_eof() {
            let arg_start = self.peek().span;
            let arg = self.parse_single_call_arg();
            if let Some(ref name) = arg.name {
                if seen_named.iter().any(|n| n == name) {
                    self.error_at(
                        arg_start,
                        format!("duplicate named argument `{name}` in call"),
                        Some("Provide each named argument at most once.".to_string()),
                    );
                } else {
                    seen_named.push(name.clone());
                }
            }
            args.push(arg);
            if self.eat(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.stop_before_comp_close = prev_comp;
        (using, args)
    }

    fn parse_single_call_arg(&mut self) -> CallArg {
        if self.check_kw("using") {
            let tok = self.peek().clone();
            self.error_at(
                tok.span,
                "`using` overrides must appear at the start of a call argument list".to_string(),
                Some("Write `f(using H = SHA256)` or `f(using H = SHA256)(args...)`.".to_string()),
            );
            self.advance();
        }
        // Support dotted named call args like `S.InitSet = {1, 2}` and normal `key = val`.
        if let Some((name, consumed)) = self.looks_like_named_call_arg() {
            for _ in 0..consumed {
                self.advance();
            }
            self.advance(); // '='
            let value = self.parse_expr();
            return CallArg {
                name: Some(name),
                value,
            };
        }
        CallArg {
            name: None,
            value: self.parse_expr(),
        }
    }

    fn looks_like_named_call_arg(&self) -> Option<(String, usize)> {
        let mut i = 0usize;
        let mut parts = Vec::new();
        loop {
            match &self.peek_at(i).kind {
                TokenKind::Ident(s) => {
                    parts.push(s.clone());
                    i += 1;
                }
                _ => return None,
            }
            if matches!(self.peek_at(i).kind, TokenKind::Dot) {
                i += 1;
                continue;
            }
            if matches!(self.peek_at(i).kind, TokenKind::Eq) {
                return Some((parts.join("."), i));
            }
            return None;
        }
    }
}

fn compound_assign_op(kind: &TokenKind) -> Option<BinOp> {
    match kind {
        TokenKind::PlusEq => Some(BinOp::Add),
        TokenKind::MinusEq => Some(BinOp::Sub),
        TokenKind::StarEq => Some(BinOp::Mul),
        TokenKind::SlashEq => Some(BinOp::Div),
        TokenKind::PercentEq => Some(BinOp::Mod),
        TokenKind::XorEq => Some(BinOp::Xor),
        TokenKind::AmpEq => Some(BinOp::BitAnd),
        TokenKind::PipeEq => Some(BinOp::BitOr),
        TokenKind::ShlEq => Some(BinOp::Shl),
        TokenKind::ShrEq => Some(BinOp::Shr),
        _ => None,
    }
}

/// Fold a pure GF(2)[X] polynomial expression (built from `X`/`x`, `0`/`1`, `+`/`xor`, and `^`
/// with integer exponent `0..=63`) into its bitmask (e.g. `X^8 + X^4 + X^3 + X + 1` -> `0x11b`).
/// Plain integer literals and bare variables are left untouched.
fn fold_gf2_poly(expr: &Expr) -> Option<u64> {
    if !matches!(
        expr,
        Expr::Binary {
            op: BinOp::Add | BinOp::Xor | BinOp::Pow,
            ..
        }
    ) {
        return None;
    }
    let (mask, has_var) = eval_gf2_poly(expr)?;
    if has_var {
        Some(mask)
    } else {
        None
    }
}

fn eval_gf2_poly(expr: &Expr) -> Option<(u64, bool)> {
    match expr {
        Expr::Ident(s) if s == "X" || s == "x" => Some((0b10u64, true)),
        Expr::Int(0) => Some((0u64, false)),
        Expr::Int(1) => Some((1u64, false)),
        Expr::Binary {
            op: BinOp::Add | BinOp::Xor,
            lhs,
            rhs,
        } => {
            let (lm, lv) = eval_gf2_poly(&lhs.node)?;
            let (rm, rv) = eval_gf2_poly(&rhs.node)?;
            Some((lm ^ rm, lv || rv))
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            if matches!(&lhs.node, Expr::Ident(s) if s == "X" || s == "x") {
                if let Expr::Int(exp) = rhs.node {
                    if (0..=63).contains(&exp) {
                        return Some((1u64 << (exp as u32), true));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn parse_int_u64(raw: &str, radix: u32) -> Option<u64> {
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

fn parse_int_expr(raw: &str, radix: u32) -> Expr {
    let digits = raw
        .strip_prefix("0x")
        .or_else(|| raw.strip_prefix("0X"))
        .or_else(|| raw.strip_prefix("0b"))
        .or_else(|| raw.strip_prefix("0B"))
        .or_else(|| raw.strip_prefix("0o"))
        .or_else(|| raw.strip_prefix("0O"))
        .unwrap_or(raw);
    match i128::from_str_radix(digits, radix) {
        Ok(v) => Expr::Int(v),
        Err(_) => Expr::BigInt(raw.to_string()),
    }
}

fn is_valid_place_target(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Index { base, .. } | Expr::Field { base, .. } => is_valid_place_target(&base.node),
        _ => false,
    }
}

fn is_valid_assign_target(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Tuple(elems) => {
            !elems.is_empty() && elems.iter().all(|e| is_valid_assign_target(&e.node))
        }
        Expr::Index { base, .. } | Expr::Field { base, .. } => is_valid_place_target(&base.node),
        _ => false,
    }
}

fn expr_to_pattern(expr: Spanned<Expr>) -> Pattern {
    let span = expr.span;
    match expr.node {
        Expr::Ident(name) => {
            if name == "_" {
                Pattern::Wildcard
            } else {
                Pattern::Ident(name)
            }
        }
        Expr::Tuple(elems) => {
            Pattern::Tuple(elems.into_iter().map(expr_to_pattern).collect())
        }
        Expr::Index { base, index } => Pattern::Index {
            base: expr_base_name(&base.node),
            index,
        },
        Expr::Field { base, field } => Pattern::Field {
            base: expr_base_name(&base.node),
            field,
        },
        Expr::Call { callee, args, .. } => Pattern::Constructor {
            name: expr_base_name(&callee.node),
            args: args.into_iter().map(|a| expr_to_pattern(a.value)).collect(),
        },
        other => Pattern::Literal(Box::new(Spanned::new(other, span))),
    }
}

fn expr_base_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", expr_base_name(&base.node), field),
        Expr::Index { base, .. } => format!("{}[]", expr_base_name(&base.node)),
        _ => String::new(),
    }
}

fn is_file_allow_attr(attr: &Attr) -> bool {
    attr.name == "allow"
}

fn is_known_type_attr_name(name: &str) -> bool {
    matches!(
        name,
        "constant_time"
            | "ct"
            | "secret"
            | "ddt"
            | "lat"
            | "device"
            | "allow"
            | "latex"
            | "circuit"
            | "zk"
            | "zk_circuit"
            | "r1cs"
            | "plonk"
            | "max_concurrency"
            | "concurrency"
            | "parallel_sessions"
            | "concurrent"
            | "ros_exposed"
            | "sequential"
            | "single_session"
            | "expected_iters"
            | "one_way"
            | "roles"
            | "correctness"
            | "auto_test"
            | "no_auto_test"
            | "inverse"
            | "seed"
    )
}

fn closest_scheme_kind(unknown: &str) -> Option<&'static str> {
    if unknown.is_empty() {
        return None;
    }
    let u_lower = unknown.to_ascii_lowercase();
    let max_dist = if u_lower.len() >= 5 { 3 } else { 2 };
    let mut best: Option<(&'static str, usize, usize)> = None;
    for &cand in crate::keywords::SCHEME_KINDS
        .iter()
        .chain(std::iter::once(&"Aead"))
    {
        let ci_dist = levenshtein_distance(&u_lower, &cand.to_ascii_lowercase());
        if ci_dist <= max_dist {
            let exact_dist = levenshtein_distance(unknown, cand);
            let better = match best {
                None => true,
                Some((_, best_ci, best_exact)) => {
                    ci_dist < best_ci || (ci_dist == best_ci && exact_dist < best_exact)
                }
            };
            if better {
                best = Some((cand, ci_dist, exact_dist));
            }
        }
    }
    best.map(|(cand, _, _)| cand)
}

fn levenshtein_distance(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    if a_chars.is_empty() {
        return b_chars.len();
    }
    if b_chars.is_empty() {
        return a_chars.len();
    }
    let mut prev: Vec<usize> = (0..=b_chars.len()).collect();
    let mut curr = vec![0usize; b_chars.len() + 1];
    for (i, &ac) in a_chars.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in b_chars.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1)
                .min(curr[j] + 1)
                .min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_chars.len()]
}
