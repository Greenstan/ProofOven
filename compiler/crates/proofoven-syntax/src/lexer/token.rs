use crate::ast::Span;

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
    pub fn ends_expr(&self) -> bool {
        matches!(
            self,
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
    }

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
