//! Canonical ProofOven keyword and contextual-keyword table (Spec 14 J.7-6, TOOL-20, SYN-16,
//! Spec 13 §3.1, Spec 15 D12).
//!
//! Single source of truth for:
//! - `lexer::keyword_or_ident` (`HARD_KEYWORDS`)
//! - parser declaration heads (`DECLARATION_KEYWORDS`)
//! - contextual keywords and their position rules (`CONTEXTUAL_KEYWORDS`)
//! - word operators (`OPERATOR_WORDS`)
//! - built-in scheme kinds (`SCHEME_KINDS`)
//! - 4-way editor highlighter and website reference parity (`scripts/sync_keywords.py --check`)

use crate::lexer::TokenKind;

/// Semantic role of a hard (always-reserved) keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeywordRole {
    /// Module or import introducer (`import`, `module`).
    Module,
    /// Hard declaration introducer (`fn`).
    Declaration,
    /// Control-flow keyword (`if`, `then`, `else`, `match`, `for`, `while`, `loop`, `break`,
    /// `continue`, `return`).
    ControlFlow,
    /// Protocol execution primitive (`verify`, `abort`, `send`, `recv`).
    Protocol,
    /// Word operator or membership keyword (`in`, `and`, `or`, `not`, `xor`).
    OperatorWord,
    /// Boolean literal (`true`, `false`).
    BooleanLiteral,
    /// Reserved unsupported quantifier (`forall`, `exists`) kept in `HARD_KEYWORDS` so the parser
    /// emits `E_SYN_UNSUPPORTED_QUANTIFIER` (SYN-16).
    ReservedUnsupportedQuantifier,
}

/// Copyable tag mirroring every hard-keyword variant of [`TokenKind`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HardKeywordKind {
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
}

impl HardKeywordKind {
    /// Convert this hard-keyword tag into its corresponding [`TokenKind`].
    pub const fn into_token_kind(self) -> TokenKind {
        match self {
            HardKeywordKind::Import => TokenKind::Import,
            HardKeywordKind::Module => TokenKind::Module,
            HardKeywordKind::Fn => TokenKind::Fn,
            HardKeywordKind::If => TokenKind::If,
            HardKeywordKind::Then => TokenKind::Then,
            HardKeywordKind::Else => TokenKind::Else,
            HardKeywordKind::Match => TokenKind::Match,
            HardKeywordKind::For => TokenKind::For,
            HardKeywordKind::While => TokenKind::While,
            HardKeywordKind::Loop => TokenKind::Loop,
            HardKeywordKind::Break => TokenKind::Break,
            HardKeywordKind::Continue => TokenKind::Continue,
            HardKeywordKind::In => TokenKind::In,
            HardKeywordKind::Return => TokenKind::Return,
            HardKeywordKind::Verify => TokenKind::Verify,
            HardKeywordKind::Abort => TokenKind::Abort,
            HardKeywordKind::Send => TokenKind::Send,
            HardKeywordKind::Recv => TokenKind::Recv,
            HardKeywordKind::And => TokenKind::And,
            HardKeywordKind::Or => TokenKind::Or,
            HardKeywordKind::Not => TokenKind::Not,
            HardKeywordKind::Xor => TokenKind::Xor,
            HardKeywordKind::True => TokenKind::True,
            HardKeywordKind::False => TokenKind::False,
            HardKeywordKind::Forall => TokenKind::Forall,
            HardKeywordKind::Exists => TokenKind::Exists,
        }
    }
}

/// Specification for one hard (always-reserved) keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HardKeywordSpec {
    pub lexeme: &'static str,
    pub kind: HardKeywordKind,
    pub role: KeywordRole,
}

/// Highlighting classification shared with the 4 editor highlighters via `scripts/sync_keywords.py`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HighlightGroup {
    /// Unconditional declaration keyword (`keyword.declaration.oven`).
    Declaration,
    /// Declaration keyword highlighted only in declaration-head position (`reduction <Name>`).
    ContextualDeclaration,
    /// Control / clause keyword (`keyword.control.oven`).
    Control,
    /// Context-only keyword highlighted exclusively in its grammar positions (`is`).
    ContextualOnly,
}

/// Specification for a parser-recognized contextual or declaration keyword.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContextualKeywordSpec {
    pub lexeme: &'static str,
    pub position_rule: &'static str,
    pub highlight_group: HighlightGroup,
}

/// The 26 hard reserved keywords recognized by the lexer (`lexer::keyword_or_ident`).
pub const HARD_KEYWORDS: &[HardKeywordSpec] = &[
    HardKeywordSpec { lexeme: "import", kind: HardKeywordKind::Import, role: KeywordRole::Module },
    HardKeywordSpec { lexeme: "module", kind: HardKeywordKind::Module, role: KeywordRole::Module },
    HardKeywordSpec { lexeme: "fn", kind: HardKeywordKind::Fn, role: KeywordRole::Declaration },
    HardKeywordSpec { lexeme: "if", kind: HardKeywordKind::If, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "then", kind: HardKeywordKind::Then, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "else", kind: HardKeywordKind::Else, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "match", kind: HardKeywordKind::Match, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "for", kind: HardKeywordKind::For, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "while", kind: HardKeywordKind::While, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "loop", kind: HardKeywordKind::Loop, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "break", kind: HardKeywordKind::Break, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "continue", kind: HardKeywordKind::Continue, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "in", kind: HardKeywordKind::In, role: KeywordRole::OperatorWord },
    HardKeywordSpec { lexeme: "return", kind: HardKeywordKind::Return, role: KeywordRole::ControlFlow },
    HardKeywordSpec { lexeme: "verify", kind: HardKeywordKind::Verify, role: KeywordRole::Protocol },
    HardKeywordSpec { lexeme: "abort", kind: HardKeywordKind::Abort, role: KeywordRole::Protocol },
    HardKeywordSpec { lexeme: "send", kind: HardKeywordKind::Send, role: KeywordRole::Protocol },
    HardKeywordSpec { lexeme: "recv", kind: HardKeywordKind::Recv, role: KeywordRole::Protocol },
    HardKeywordSpec { lexeme: "and", kind: HardKeywordKind::And, role: KeywordRole::OperatorWord },
    HardKeywordSpec { lexeme: "or", kind: HardKeywordKind::Or, role: KeywordRole::OperatorWord },
    HardKeywordSpec { lexeme: "not", kind: HardKeywordKind::Not, role: KeywordRole::OperatorWord },
    HardKeywordSpec { lexeme: "xor", kind: HardKeywordKind::Xor, role: KeywordRole::OperatorWord },
    HardKeywordSpec { lexeme: "true", kind: HardKeywordKind::True, role: KeywordRole::BooleanLiteral },
    HardKeywordSpec { lexeme: "false", kind: HardKeywordKind::False, role: KeywordRole::BooleanLiteral },
    HardKeywordSpec { lexeme: "forall", kind: HardKeywordKind::Forall, role: KeywordRole::ReservedUnsupportedQuantifier },
    HardKeywordSpec { lexeme: "exists", kind: HardKeywordKind::Exists, role: KeywordRole::ReservedUnsupportedQuantifier },
];

/// Exact parser declaration heads accepted by `parser::parse_top_decl`.
///
/// Phantom `oracle_model` is intentionally absent, and `proof` lives in [`CONTEXTUAL_KEYWORDS`]
/// as a `theorem`/`lemma` clause rather than a top-level declaration (TOOL-20).
pub const DECLARATION_KEYWORDS: &[ContextualKeywordSpec] = &[
    ContextualKeywordSpec { lexeme: "level", position_rule: "top-level rigor header: level L0|L1|L2|L3", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "module", position_rule: "module declaration head (hard keyword): module <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "secparam", position_rule: "security parameter declaration: secparam <Name> = <Expr>", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "const", position_rule: "compile-time constant declaration: const <Name> [: <Type>] = <Expr>", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "type", position_rule: "type alias declaration: type <Name> = <Type>", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "field", position_rule: "finite field declaration: field <Name> = <Expr>", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "struct", position_rule: "struct declaration: struct <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "enum", position_rule: "enum declaration: enum <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "algebra", position_rule: "algebraic structure declaration: algebra <Name> : <Bound>", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "sbox", position_rule: "substitution box declaration: sbox <Name>(...) = [...]", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "scheme", position_rule: "cryptographic scheme declaration: scheme <Name>(...)? [is <Kind>]:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "impl", position_rule: "implementation block declaration: impl <Path> [for <Type>]:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "stub", position_rule: "ideal or constrained stub declaration: stub <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "oracle", position_rule: "oracle declaration: oracle <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "assumption", position_rule: "hardness assumption declaration: assumption <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "functionality", position_rule: "ideal UC functionality declaration: functionality <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "protocol", position_rule: "interactive protocol declaration: protocol <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "zk_tx", position_rule: "zero-knowledge transaction declaration: zk_tx <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "contract", position_rule: "stateful verifier contract declaration: contract <Name>(...):", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "game", position_rule: "security game declaration: game <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "simulator", position_rule: "ideal-world simulator declaration: simulator <Name> for <Proto> realizing <Func>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "scenario", position_rule: "protocol scenario declaration: scenario \"<Name>\" for <Proto>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "detector", position_rule: "custom cryptanalysis detector declaration: detector <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "attack_model", position_rule: "custom adversary capability declaration: attack_model <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "test", position_rule: "deterministic unit test declaration: test \"<Name>\":", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "property", position_rule: "randomized property test declaration: property \"<Name>\":", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "bench", position_rule: "benchmark block declaration: bench \"<Name>\":", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "lemma", position_rule: "auxiliary proof lemma declaration: lemma <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "theorem", position_rule: "security theorem declaration: theorem <Name>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "refine", position_rule: "concrete parameter refinement declaration: refine <Theorem>:", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "sketch", position_rule: "unimplemented signature sketch declaration: sketch <Name>(...)", highlight_group: HighlightGroup::Declaration },
    ContextualKeywordSpec { lexeme: "reduction", position_rule: "reduction declaration head: reduction <Name>(...) [for <Assumption>]:", highlight_group: HighlightGroup::ContextualDeclaration },
];

/// Position rules for the contextual `is` keyword (Spec 13 §3.1 and Spec 15 D12).
pub const IS_POSITION_RULES: &[&str] = &[
    "after scheme head: scheme S is Kind",
    "in theorem claim: claim: S is Notion",
];

/// Contextual clause, protocol, proof, stub, scenario, quantum, and built-in statement keywords.
///
/// Every entry remains lexed as `TokenKind::Ident` so it stays usable as an ordinary variable name
/// outside its grammar position.
pub const CONTEXTUAL_KEYWORDS: &[ContextualKeywordSpec] = &[
    ContextualKeywordSpec { lexeme: "let", position_rule: "local binding statement: let [mut] <Pattern> = <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "mut", position_rule: "mutability modifier after let: let mut <Ident> = <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "round", position_rule: "protocol round header: round <n|r in range>:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "phase", position_rule: "protocol phase header: phase <Name>:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "party", position_rule: "protocol party block: party <Name>:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "parties", position_rule: "functionality or scenario participant list: parties: <P1>, <P2>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "on", position_rule: "handler clause in functionality, game, attack, or detector: on <Event>:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "case", position_rule: "proof corruption case split: case honest|corrupt(<Parties>):", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "using", position_rule: "proof reduction/simulator witness or primitive swap: using <Name>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "with", position_rule: "game patch block: game H2 = H1 with:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "replace", position_rule: "game patch substitution: replace <Target> by <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "step", position_rule: "scenario execution step: step round <r>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "state", position_rule: "persistent state clause in protocol, functionality, or contract: state: ...", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "leakage", position_rule: "ideal functionality leakage signature: leakage: ...", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "input", position_rule: "functionality input handler trigger: on input(<Party>, <Msg>):", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "inputs", position_rule: "scenario input bindings block: inputs:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "output", position_rule: "party or simulator output statement: output <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "leak", position_rule: "functionality leakage emission statement: leak(...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "deliver", position_rule: "functionality message delivery statement: deliver(<Party>, <Msg>)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "require", position_rule: "constraint block in zk_tx or contract: require:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "requires", position_rule: "protocol or theorem prerequisite clause: requires <Capability>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "assuming", position_rule: "protocol or theorem hardness assumption clause: assuming <Assumption>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "realizes", position_rule: "protocol header or claim UC realization relation: <Proto> realizes <Func>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "threat", position_rule: "protocol, theorem, or stub adversary model clause: threat[:] <Model>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "oracles", position_rule: "protocol oracle binding clause: oracles <Name>: <Model>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "channels", position_rule: "protocol channel specification clause: channels: ...", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "public", position_rule: "public visibility clause in zk_tx or contract", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "private", position_rule: "private witness input clause in zk_tx: private: (...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "claim", position_rule: "theorem or lemma security claim clause: claim: <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "bound", position_rule: "theorem or lemma advantage bound clause: bound: <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "check_bound", position_rule: "proof bound verification clause: check_bound <Expr> <= <Bound>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "by", position_rule: "proof hop tactic, replace target, or simulator synthesis: by <Tactic>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "loss", position_rule: "hop-chain distinguishing loss annotation: | loss: <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "admit", position_rule: "explicitly marked proof gap tactic: by admit(\"reason\")", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "declassify", position_rule: "information-flow explicit declassification statement", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "erase", position_rule: "secret-memory erasure statement", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "discard", position_rule: "explicit value or quantum register discard statement", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "apply", position_rule: "quantum gate application statement: apply <Gate>(<Qubit>)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "ctrl", position_rule: "controlled quantum gate modifier: ctrl <Gate>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "adjoint", position_rule: "adjoint quantum gate modifier: adjoint <Gate>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "measure", position_rule: "computational-basis quantum measurement statement", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "measure_proj", position_rule: "projective quantum measurement statement", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "where", position_rule: "constraint clause in impl, scenario sampling, or protocol headers", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "decreases", position_rule: "termination measure annotation on functions: decreases <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "expected_iters", position_rule: "loop iteration annotation: while cond (@ expected_iters(k)):", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "expect", position_rule: "scenario expectation assertion clause: expect: <Prop1>, <Prop2>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "attack", position_rule: "scenario adversary hook block: attack <Name>:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "print", position_rule: "runtime diagnostic print statement: print(...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "log", position_rule: "structured trace log statement: log(...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "assert", position_rule: "unit test or property assertion statement: assert(cond[, msg])", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "yield", position_rule: "intermediate protocol or generator output statement: yield <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "time", position_rule: "benchmark timing statement inside bench: time(<Expr>, iters = n)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "bigo", position_rule: "asymptotic scaling sweep inside bench: bigo(<Target>, vary = (...))", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "plot", position_rule: "benchmark plot statement inside bench: plot(xs = ..., ys = ...)", highlight_group: HighlightGroup::Control },
    // Proof clause moved out of top-level declarations (TOOL-20)
    ContextualKeywordSpec { lexeme: "proof", position_rule: "proof block clause inside theorem or lemma: proof:", highlight_group: HighlightGroup::Control },
    // TOOL-20 missing parser-recognized contextual keywords
    ContextualKeywordSpec { lexeme: "cohort", position_rule: "protocol participant cohort declaration: cohort <Name>(size: n, threshold: t)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "on_heal", position_rule: "mobile-adversary heal handler in protocol: on_heal(<Party>):", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "law", position_rule: "algebraic law clause inside stub: law <Name>(...): <Expr>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "properties", position_rule: "required capability list inside stub: properties: [...]", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "view", position_rule: "statefulness and visibility constraints inside stub: view: [...]", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "forbid", position_rule: "disallowed properties or primitives inside stub or attack_model: forbid: [...]", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "min_bits", position_rule: "minimum classical/quantum bit security inside stub: min_bits: ...", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "synthesize", position_rule: "automatic simulator synthesis clause: simulator S for P realizing F by synthesize", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "realizing", position_rule: "simulator target functionality clause: simulator S for P realizing F:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "network", position_rule: "scenario network topology block: network:", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "forward", position_rule: "scenario attack action forwarding a captured message: forward <Cap>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "inject", position_rule: "scenario attack action injecting a message: inject <Msg> into (...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "when", position_rule: "guard clause on functionality input or protocol on_heal handlers: when <Cond>", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "vary", position_rule: "parameter sweep clause inside bench bigo: vary = (n: 1..32)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "size", position_rule: "named cohort cardinality argument: cohort <Name>(size: n, threshold: t)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "into", position_rule: "destination target clause in scenario inject: inject <Msg> into (...)", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "as", position_rule: "alias or idealization binder in import, stub, and attack message capture", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "max", position_rule: "bound aggregation combinator in check_bound: check_bound max(...) <= bound", highlight_group: HighlightGroup::Control },
    ContextualKeywordSpec { lexeme: "threshold", position_rule: "corruption threshold parameter in cohort and Mobile(threshold: t)", highlight_group: HighlightGroup::Control },
    // Context-only keyword (Spec 13 §3.1 + Spec 15 D12)
    ContextualKeywordSpec { lexeme: "is", position_rule: "after scheme head: scheme S is Kind; in theorem claim: claim: S is Notion", highlight_group: HighlightGroup::ContextualOnly },
];

/// Word-form logical, bitwise, set, and composition operators.
pub const OPERATOR_WORDS: &[&str] = &[
    "and",
    "or",
    "not",
    "xor",
    "inter",
    "union",
    "tensor",
    "after",
    "clmul",
];

/// Built-in cryptographic scheme contract kinds recognized after `scheme <Name> is <Kind>`
/// (Spec 13 §4.1).
pub const SCHEME_KINDS: &[&str] = &[
    "SymEnc",
    "PKE",
    "KEM",
    "Sig",
    "MAC",
    "Hash",
    "Codec",
    "BlockCipher",
    "Commitment",
];

/// Look up a hard keyword specification by lexeme.
pub fn lookup_hard_keyword(text: &str) -> Option<&'static HardKeywordSpec> {
    let idx = match text {
        "import" => 0,
        "module" => 1,
        "fn" => 2,
        "if" => 3,
        "then" => 4,
        "else" => 5,
        "match" => 6,
        "for" => 7,
        "while" => 8,
        "loop" => 9,
        "break" => 10,
        "continue" => 11,
        "in" => 12,
        "return" => 13,
        "verify" => 14,
        "abort" => 15,
        "send" => 16,
        "recv" => 17,
        "and" => 18,
        "or" => 19,
        "not" => 20,
        "xor" => 21,
        "true" => 22,
        "false" => 23,
        "forall" => 24,
        "exists" => 25,
        _ => return None,
    };
    Some(&HARD_KEYWORDS[idx])
}

/// Fast single-source-of-truth token lookup used by [`crate::lexer::keyword_or_ident`].
pub fn hard_keyword_token(text: &str) -> Option<TokenKind> {
    lookup_hard_keyword(text).map(|spec| spec.kind.into_token_kind())
}

/// Returns `true` if `text` is one of the 26 hard reserved keywords.
pub fn is_hard_keyword(text: &str) -> bool {
    lookup_hard_keyword(text).is_some()
}

/// Look up a declaration keyword specification by lexeme.
pub fn lookup_declaration_keyword(text: &str) -> Option<&'static ContextualKeywordSpec> {
    DECLARATION_KEYWORDS.iter().find(|spec| spec.lexeme == text)
}

/// Returns `true` if `text` is a recognized top-level declaration head.
pub fn is_declaration_keyword(text: &str) -> bool {
    lookup_declaration_keyword(text).is_some()
}

/// Look up a contextual keyword specification by lexeme.
pub fn lookup_contextual_keyword(text: &str) -> Option<&'static ContextualKeywordSpec> {
    CONTEXTUAL_KEYWORDS.iter().find(|spec| spec.lexeme == text)
}

/// Returns `true` if `text` is a recognized word operator.
pub fn is_operator_word(text: &str) -> bool {
    OPERATOR_WORDS.contains(&text)
}

/// Returns `true` if `text` is one of the built-in scheme kinds (Spec 13 §4.1).
pub fn is_scheme_kind(text: &str) -> bool {
    SCHEME_KINDS.contains(&text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hard_keyword_lookup_matches_table_order_and_lexer() {
        assert_eq!(HARD_KEYWORDS.len(), 26);
        for spec in HARD_KEYWORDS {
            let found = lookup_hard_keyword(spec.lexeme)
                .unwrap_or_else(|| panic!("missing lookup for hard keyword {}", spec.lexeme));
            assert_eq!(found, spec);
            assert_eq!(
                crate::lexer::keyword_or_ident(spec.lexeme),
                spec.kind.into_token_kind()
            );
        }
    }
}
