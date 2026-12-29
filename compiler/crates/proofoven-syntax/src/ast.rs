use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub fn new(start: usize, end: usize, line: usize, col: usize) -> Self {
        Self { start, end, line, col }
    }

    pub fn merge(self, other: Span) -> Span {
        Span {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
            line: self.line.min(other.line),
            col: if self.line <= other.line { self.col } else { other.col },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Spanned<T> {
    pub node: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    pub fn new(node: T, span: Span) -> Self {
        Self { node, span }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParseError {
    pub code: String,
    pub message: String,
    pub span: Span,
    pub hint: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Level {
    L0,
    L1,
    L2,
    L3,
}

impl Default for Level {
    fn default() -> Self {
        Self::L1
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SourceFile {
    pub items: Vec<Spanned<TopDecl>>,
    pub source: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Attr {
    pub name: String,
    pub args: Vec<CallArg>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportItem {
    pub path: Vec<String>,
    pub group: Vec<String>,
    pub alias: Option<String>,
}

/// A `cohort <Name>(size, threshold: t)` participant cohort declaration
/// (Spec 14 PRO-21). Dedicated AST node instead of an encoded `OnHandler`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CohortDecl {
    pub name: String,
    pub size: Spanned<Expr>,
    pub threshold: Option<Spanned<Expr>>,
}

/// Structured `@ Cost { ... }` annotation on a function (Spec 14 DCL-21).
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct CostSpec {
    #[serde(default)]
    pub time: Option<Spanned<Expr>>,
    #[serde(default)]
    pub rounds: Option<Spanned<Expr>>,
    #[serde(default)]
    pub queries: Option<Spanned<Expr>>,
    #[serde(default)]
    pub space: Option<Spanned<Expr>>,
    #[serde(default)]
    pub comm_bits: Option<Spanned<Expr>>,
}

impl CostSpec {
    pub fn time_expr(&self) -> Option<&Spanned<Expr>> {
        self.time.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub default: Option<Spanned<Expr>>,
    pub is_secparam: bool,
    pub is_const: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeExpr {
    Named {
        path: Vec<String>,
        args: Vec<TypeArg>,
    },
    Bits(Option<Box<Spanned<Expr>>>),
    Word(Box<Spanned<Expr>>),
    Array {
        elem: Box<TypeExpr>,
        len: Option<Box<Spanned<Expr>>>,
    },
    Tuple(Vec<TypeExpr>),
    Fn {
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
    },
    Circuit {
        input: Box<TypeExpr>,
        output: Box<TypeExpr>,
    },
    Share {
        inner: Box<TypeExpr>,
        threshold: Box<Spanned<Expr>>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TypeArg {
    Type(TypeExpr),
    Expr(Spanned<Expr>),
    Named {
        name: String,
        value: Box<TypeArg>,
    },
    Star,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TopDecl {
    Level(Level),
    Import(Vec<ImportItem>),
    Module {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        body: Vec<Spanned<TopDecl>>,
    },
    SecParam {
        name: String,
        default: Option<Spanned<Expr>>,
    },
    Const {
        name: String,
        ty: Option<TypeExpr>,
        value: Spanned<Expr>,
    },
    TypeAlias {
        name: String,
        params: Vec<Param>,
        target: Option<TypeExpr>,
    },
    Struct {
        attrs: Vec<Attr>,
        name: String,
        fields: Vec<(String, TypeExpr)>,
    },
    Enum {
        attrs: Vec<Attr>,
        name: String,
        variants: Vec<(String, Vec<TypeExpr>)>,
    },
    Algebra {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        bounds: Vec<String>,
        alias: Option<TypeExpr>,
        body: Vec<Spanned<TopDecl>>,
    },
    SBox {
        attrs: Vec<Attr>,
        name: String,
        param: Param,
        ret: Option<TypeExpr>,
        /// Optional `where` binding list (DCL-14): local bindings evaluated before
        /// the sbox table/body.
        #[serde(default)]
        where_binds: Vec<(String, Spanned<Expr>)>,
        table: Option<Vec<Spanned<Expr>>>,
        body: Vec<Spanned<Stmt>>,
    },
    Scheme {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        #[serde(default)]
        kinds: Vec<String>,
        bounds: Vec<String>,
        body: Vec<Spanned<TopDecl>>,
    },
    SchemeAlias {
        attrs: Vec<Attr>,
        name: String,
        value: Spanned<Expr>,
    },
    Impl {
        attrs: Vec<Attr>,
        path: Vec<String>,
        for_ty: Option<TypeExpr>,
        #[serde(default)]
        where_clause: Option<Spanned<Expr>>,
        body: Vec<Spanned<TopDecl>>,
    },
    Stub {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ty: Option<TypeExpr>,
        #[serde(default)]
        as_ideal: Option<Spanned<StubIdealModel>>,
        #[serde(default)]
        constraints: StubConstraints,
        body: Vec<Spanned<Stmt>>,
    },
    Oracle {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ty: Option<TypeExpr>,
        body: Vec<Spanned<Stmt>>,
    },
    Assumption {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        body: Vec<Spanned<Stmt>>,
        #[serde(default)]
        games: Vec<Spanned<TopDecl>>,
    },
    Reduction {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        assumption: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
        #[serde(default)]
        methods: Vec<Spanned<TopDecl>>,
    },
    Functionality {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        parties: Vec<String>,
        state: Vec<(String, Spanned<Expr>)>,
        leakage: Vec<(String, Option<TypeExpr>)>,
        body: Vec<Spanned<ProtoStmt>>,
        #[serde(default)]
        cohorts: Vec<Spanned<CohortDecl>>,
    },
    Protocol {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        #[serde(default)]
        parties: Vec<String>,
        realizes: Option<Spanned<Expr>>,
        requires: Vec<Spanned<Expr>>,
        assuming: Vec<Spanned<Expr>>,
        threat: Option<String>,
        oracles: Vec<(String, Spanned<Expr>)>,
        #[serde(default)]
        channels: Vec<Spanned<String>>,
        body: Vec<Spanned<ProtoStmt>>,
        #[serde(default)]
        cohorts: Vec<Spanned<CohortDecl>>,
    },
    ZkTx {
        attrs: Vec<Attr>,
        name: String,
        public_params: Vec<Param>,
        private_params: Vec<Param>,
        state: Vec<(String, Spanned<Expr>)>,
        requires: Vec<Spanned<Stmt>>,
    },
    Game {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        base: Option<Spanned<Expr>>,
        patches: Vec<Spanned<GamePatch>>,
        body: Vec<Spanned<Stmt>>,
    },
    Simulator {
        attrs: Vec<Attr>,
        name: String,
        for_proto: Spanned<Expr>,
        realizing: Spanned<Expr>,
        synthesize: bool,
        body: Vec<Spanned<Stmt>>,
    },
    Scenario {
        attrs: Vec<Attr>,
        name: String,
        target: Spanned<Expr>,
        seed: Option<u64>,
        inputs: Vec<Spanned<InputBind>>,
        parties: Vec<String>,
        attacks: Vec<Spanned<AttackBlock>>,
        steps: Vec<Spanned<Stmt>>,
        expects: Vec<Spanned<Expr>>,
    },
    Detector {
        attrs: Vec<Attr>,
        name: String,
        ir_layer: String,
        body: Vec<Spanned<Stmt>>,
    },
    AttackModel {
        attrs: Vec<Attr>,
        name: String,
        ir_layer: String,
        body: Vec<Spanned<Stmt>>,
    },
    Test {
        attrs: Vec<Attr>,
        name: String,
        body: Vec<Spanned<Stmt>>,
    },
    Property {
        attrs: Vec<Attr>,
        name: String,
        trials: usize,
        body: Vec<Spanned<Stmt>>,
    },
    Bench {
        attrs: Vec<Attr>,
        name: Option<String>,
        body: Vec<Spanned<Stmt>>,
    },
    Fn {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ret: Option<TypeExpr>,
        #[serde(default)]
        cost: Option<CostSpec>,
        #[serde(default)]
        decreases: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Sketch {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ret: Option<TypeExpr>,
    },
    Lemma {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        headers: TheoremHeaders,
        proof: Vec<Spanned<ProofItem>>,
    },
    Theorem {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        headers: TheoremHeaders,
        proof: Vec<Spanned<ProofItem>>,
        refine: Vec<Spanned<Stmt>>,
    },
    Refine {
        target: String,
        body: Vec<Spanned<Stmt>>,
    },
    Stmt(Stmt),
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct StubMinBits {
    pub classical: Option<u16>,
    pub quantum: Option<u16>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StubLaw {
    pub name: String,
    pub params: Vec<Param>,
    pub expr: Spanned<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct StubConstraints {
    pub properties: Vec<Spanned<String>>,
    pub view: Vec<Spanned<String>>,
    pub forbid: Vec<Spanned<String>>,
    pub threat: Option<Spanned<String>>,
    pub min_bits: Option<StubMinBits>,
    pub laws: Vec<StubLaw>,
}

impl StubConstraints {
    pub fn is_empty(&self) -> bool {
        self.properties.is_empty()
            && self.view.is_empty()
            && self.forbid.is_empty()
            && self.threat.is_none()
            && self.min_bits.is_none()
            && self.laws.is_empty()
    }
}

/// Structured ideal-object identifier for `stub ... as <IdealModel>` (Spec 14 DCL-19).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StubIdealModelKind {
    RandomOracle,
    IdealPrf,
    IdealCipher,
    IdealPermutation,
    IdealSignature,
    Functionality,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StubIdealModel {
    pub kind: StubIdealModelKind,
    /// Source-level model identifier (e.g. `RandomOracle`, `IdealPRF`, `F_OT`).
    pub name: String,
    /// Structured argument texts (e.g. a domain tag or functionality argument).
    #[serde(default)]
    pub args: Vec<String>,
}

fn ideal_arg_text(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => s.clone(),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => bs.iter().map(|b| format!("{b:02x}")).collect(),
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", ideal_arg_text(&base.node)),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Neg => format!("-{}", ideal_arg_text(&expr.node)),
            UnaryOp::BitNot => format!("~{}", ideal_arg_text(&expr.node)),
            UnaryOp::Not => format!("not {}", ideal_arg_text(&expr.node)),
            UnaryOp::Inv => format!("{}^-1", ideal_arg_text(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => {
            format!("{} {:?} {}", ideal_arg_text(&lhs.node), op, ideal_arg_text(&rhs.node))
        }
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter().map(|x| ideal_arg_text(&x.node)).collect::<Vec<_>>().join(", ")
        ),
        Expr::List(xs) => format!(
            "[{}]",
            xs.iter().map(|x| ideal_arg_text(&x.node)).collect::<Vec<_>>().join(", ")
        ),
        Expr::Call { callee, args, .. } => format!(
            "{}({})",
            ideal_arg_text(&callee.node),
            args.iter()
                .map(|a| ideal_arg_text(&a.value.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => "<expr>".to_string(),
    }
}

impl StubIdealModel {
    pub fn from_expr(expr: &Expr) -> Self {
        let (name, arg_exprs): (String, Vec<&Expr>) = match expr {
            Expr::Ident(s) => (s.clone(), Vec::new()),
            Expr::Call { callee, args, .. } => {
                let cname = match &callee.node {
                    Expr::Ident(s) => s.clone(),
                    Expr::Field { base, field } => {
                        format!("{}.{}", ideal_arg_text(&base.node), field)
                    }
                    other => ideal_arg_text(other),
                };
                (cname, args.iter().map(|a| &a.value.node).collect())
            }
            Expr::Field { field, .. } => (field.clone(), Vec::new()),
            other => (ideal_arg_text(other), Vec::new()),
        };
        let norm: String = name
            .chars()
            .filter(|c| c.is_ascii_alphanumeric())
            .map(|c| c.to_ascii_lowercase())
            .collect();
        let kind = match norm.as_str() {
            "randomoracle" | "rom" | "qrom" | "ro" | "idealro" | "lazyro" | "eagerro"
            | "randoracle" => StubIdealModelKind::RandomOracle,
            "idealprf" | "prf" | "randomfunction" => StubIdealModelKind::IdealPrf,
            "idealcipher" | "idealblockcipher" | "icm" => StubIdealModelKind::IdealCipher,
            "idealpermutation" | "idealperm" | "randompermutation" | "randomperm" => {
                StubIdealModelKind::IdealPermutation
            }
            "idealsignature" | "idealsig" => StubIdealModelKind::IdealSignature,
            _ if name.starts_with("F_") || name.eq_ignore_ascii_case("functionality") => {
                StubIdealModelKind::Functionality
            }
            _ => StubIdealModelKind::Other,
        };
        Self {
            kind,
            name,
            args: arg_exprs.into_iter().map(ideal_arg_text).collect(),
        }
    }

    pub fn is_random_oracle(&self) -> bool {
        self.kind == StubIdealModelKind::RandomOracle
    }

    pub fn is_rom_or_fs(&self) -> bool {
        if self.kind == StubIdealModelKind::RandomOracle {
            return true;
        }
        let norm: String = self
            .name
            .chars()
            .filter(|c| c.is_ascii_alphanumeric())
            .map(|c| c.to_ascii_lowercase())
            .collect();
        matches!(
            norm.as_str(),
            "fiatshamir" | "fs" | "lazyro" | "eagerro"
        )
    }

    pub fn random_oracle_tag(&self) -> Option<&str> {
        if self.is_random_oracle() {
            self.args.first().map(String::as_str)
        } else {
            None
        }
    }

    pub fn id_string(&self) -> String {
        if self.args.is_empty() {
            self.name.clone()
        } else {
            format!("{}({})", self.name, self.args.join(","))
        }
    }
}

/// Idealized oracle or algebraic group model modifier parsed from a `threat` clause
/// (e.g., `in ROM(H)`, `in QROM(H)`, `in AGM(G)`, `in GGM(G)`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IdealizedModel {
    Rom(String),
    Qrom(String),
    Agm(String),
    Ggm(String),
}

/// Extract all idealized oracle / algebraic group model modifiers from a `threat` string
/// (supports `in ROM(H)`, `in QROM(H)`, `in AGM(G)`, `in GGM(G)`, including combined
/// clauses like `PPT in AGM(G), ROM(H)` or `QPT in QROM(H)`).
pub fn parse_threat_models(threat: &str) -> Vec<IdealizedModel> {
    let mut out = Vec::new();
    let bytes = threat.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Match word boundary for QROM / ROM / AGM / GGM followed by optional spaces and `(`.
        let is_ident_start =
            bytes[i].is_ascii_alphabetic() && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_');
        if is_ident_start {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &threat[start..i];
            let kind = match word {
                "ROM" => Some("ROM"),
                "QROM" => Some("QROM"),
                "AGM" => Some("AGM"),
                "GGM" => Some("GGM"),
                _ => None,
            };
            if let Some(k) = kind {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < len && bytes[j] == b'(' {
                    j += 1;
                    let arg_start = j;
                    let mut depth = 1usize;
                    while j < len && depth > 0 {
                        match bytes[j] {
                            b'(' => depth += 1,
                            b')' => depth -= 1,
                            _ => {}
                        }
                        if depth > 0 {
                            j += 1;
                        }
                    }
                    let arg = threat[arg_start..j].trim().to_string();
                    if j < len && bytes[j] == b')' {
                        j += 1;
                    }
                    let model = match k {
                        "ROM" => IdealizedModel::Rom(arg),
                        "QROM" => IdealizedModel::Qrom(arg),
                        "AGM" => IdealizedModel::Agm(arg),
                        "GGM" => IdealizedModel::Ggm(arg),
                        _ => unreachable!(),
                    };
                    out.push(model);
                    i = j;
                    continue;
                }
            }
        } else {
            i += 1;
        }
    }

    out
}

#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct TheoremHeaders {
    pub requires: Vec<Spanned<Expr>>,
    pub assuming: Vec<Spanned<Expr>>,
    pub threat: Option<String>,
    pub claim: Option<Spanned<Expr>>,
    pub bound: Option<Spanned<Expr>>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum GamePatch {
    Replace {
        target: Spanned<Expr>,
        replacement: Spanned<Expr>,
    },
    OnHandler {
        trigger: String,
        args: Vec<Spanned<Expr>>,
        guard: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Stmt(Stmt),
}

/// Closed set of proof-case kinds (Spec 14 PRF-08).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CaseKind {
    Honest,
    Corrupt,
    Malicious,
    Sim,
}

impl CaseKind {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "honest" => Some(Self::Honest),
            "corrupt" => Some(Self::Corrupt),
            "malicious" => Some(Self::Malicious),
            "sim" => Some(Self::Sim),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Honest => "honest",
            Self::Corrupt => "corrupt",
            Self::Malicious => "malicious",
            Self::Sim => "sim",
        }
    }

    pub const fn is_corrupt_case(self) -> bool {
        matches!(self, Self::Corrupt | Self::Malicious | Self::Sim)
    }

    /// Compatibility helper for consumers that compare the case kind as text.
    #[allow(clippy::wrong_self_convention)]
    pub fn eq_ignore_ascii_case(&self, other: &str) -> bool {
        self.as_str().eq_ignore_ascii_case(other)
    }
}

impl std::fmt::Display for CaseKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ProofItem {
    Case {
        kind: CaseKind,
        parties: Vec<String>,
        using: Option<Spanned<Expr>>,
        body: Vec<Spanned<ProofItem>>,
    },
    Game {
        name: String,
        base: Option<Spanned<Expr>>,
        patches: Vec<Spanned<GamePatch>>,
        body: Vec<Spanned<Stmt>>,
    },
    HopChain {
        start: Spanned<Expr>,
        hops: Vec<HopStep>,
    },
    ByStrategy(HopStrategy),
    CheckBound {
        lhs: Spanned<Expr>,
        rhs: Spanned<Expr>,
    },
    Stmt(Stmt),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HopStep {
    pub target: Spanned<Expr>,
    pub strategy: HopStrategy,
    pub loss: Option<Spanned<Expr>>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HopStrategy {
    pub kind: String,
    pub detail: String,
    pub args: Vec<Spanned<Expr>>,
    #[serde(default)]
    pub loss: Option<Box<Spanned<Expr>>>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum InputBindKind {
    Exact(Spanned<Expr>),
    Random {
        dist: Spanned<Expr>,
        constraint: Option<Spanned<Expr>>,
    },
    Generator(Spanned<Expr>),
    Coins {
        label: String,
        round: Option<Spanned<Expr>>,
        value: Spanned<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InputBind {
    pub target: Vec<String>,
    pub index: Option<Spanned<Expr>>,
    pub kind: InputBindKind,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackBlock {
    pub name: String,
    #[serde(default)]
    pub body: Vec<Spanned<Stmt>>,
    #[serde(default)]
    pub handlers: Vec<AttackHandler>,
}

/// Structured scenario attack handler (`on msg(from = A, round = 2) as cap:`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackHandler {
    pub trigger: String,
    pub args: Vec<CallArg>,
    pub capture: Option<String>,
    pub body: Vec<AttackAction>,
}

/// Interception / corruption action inside an attack handler.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum AttackAction {
    Forward { value: Spanned<Expr> },
    Drop { value: Spanned<Expr> },
    Inject { value: Spanned<Expr>, args: Vec<CallArg> },
    Stmt(Spanned<Stmt>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ProtoStmt {
    State(Vec<(String, Spanned<Expr>)>),
    ManualRound {
        round_num: u64,
        body: Vec<Spanned<ProtoStmt>>,
    },
    LoopRound {
        var: String,
        range: Spanned<Expr>,
        body: Vec<Spanned<ProtoStmt>>,
    },
    Phase {
        name: String,
        body: Vec<Spanned<ProtoStmt>>,
    },
    PartyBlock {
        party: String,
        body: Vec<Spanned<Stmt>>,
    },
    SendArrow {
        from: String,
        to: String,
        msg: Spanned<Expr>,
    },
    OnHandler {
        trigger: String,
        args: Vec<Spanned<Expr>>,
        guard: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Stmt(Stmt),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    Ident(String),
    Wildcard,
    Tuple(Vec<Pattern>),
    Index { base: String, index: Box<Spanned<Expr>> },
    Field { base: String, field: String },
    Literal(Box<Spanned<Expr>>),
    Constructor { name: String, args: Vec<Pattern> },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Stmt {
    Assign {
        pattern: Pattern,
        ty: Option<TypeExpr>,
        value: Spanned<Expr>,
    },
    Sample {
        pattern: Pattern,
        dist: Spanned<Expr>,
    },
    Recv {
        pattern: Pattern,
        source: Spanned<Expr>,
        #[serde(default)]
        from_recv: bool,
    },
    Verify {
        cond: Spanned<Expr>,
        abort_msg: Option<String>,
    },
    Assert {
        cond: Spanned<Expr>,
        msg: Option<String>,
    },
    Print(Vec<Spanned<Expr>>),
    Log(Vec<Spanned<Expr>>),
    Output(Spanned<Expr>),
    Deliver {
        party: String,
        msg: Spanned<Expr>,
    },
    Leak(Vec<CallArg>),
    Send {
        msg: Spanned<Expr>,
        to: String,
    },
    Yield(Spanned<Expr>),
    Return(Option<Spanned<Expr>>),
    Abort(Option<String>),
    Break(Option<Spanned<Expr>>),
    Continue,
    For {
        var: Pattern,
        iter: Spanned<Expr>,
        body: Vec<Spanned<Stmt>>,
    },
    While {
        cond: Spanned<Expr>,
        expected_iters: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Loop {
        body: Vec<Spanned<Stmt>>,
    },
    If {
        cond: Spanned<Expr>,
        then_branch: Vec<Spanned<Stmt>>,
        else_branch: Option<Vec<Spanned<Stmt>>>,
    },
    Match {
        scrutinee: Spanned<Expr>,
        arms: Vec<(Pattern, Vec<Spanned<Stmt>>)>,
    },
    StepRound {
        round: Spanned<Expr>,
    },
    Time {
        expr: Spanned<Expr>,
        iters: Option<Spanned<Expr>>,
        device: Option<String>,
    },
    BigO {
        target: Spanned<Expr>,
        vary: Vec<(String, Spanned<Expr>)>,
    },
    Plot {
        args: Vec<CallArg>,
    },
    Expr(Spanned<Expr>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallArg {
    pub name: Option<String>,
    pub value: Spanned<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    BitNot,
    Not,
    /// Postfix inverse operator `x^-1` / `f^-1` (Spec 13 D7 / Spec 14 SYN-23).
    Inv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Pow,
    Mul,
    Div,
    Mod,
    ClMul,
    Add,
    Sub,
    RotL,
    RotR,
    Shl,
    Shr,
    Concat,
    Inter,
    Union,
    BitAnd,
    Xor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Indist,
    IndistComp,
    IndistStat,
    IndistPerf,
    /// Contextual `claim: S is N` scheme-notion satisfaction operator (Spec 15 D12).
    IsNotion,
    And,
    Or,
    Implies,
    Iff,
    Tensor,
    After,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LambdaBody {
    Expr(Box<Spanned<Expr>>),
    Block(Vec<Spanned<Stmt>>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expr {
    Int(i128),
    BigInt(String),
    Float(f64),
    Bool(bool),
    Str(String),
    Bits {
        raw: String,
        width: Option<usize>,
    },
    HexBytes(Vec<u8>),
    Ident(String),
    Unary {
        op: UnaryOp,
        expr: Box<Spanned<Expr>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
    Call {
        callee: Box<Spanned<Expr>>,
        using: Vec<(String, Spanned<Expr>)>,
        args: Vec<CallArg>,
    },
    Field {
        base: Box<Spanned<Expr>>,
        field: String,
    },
    Index {
        base: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    Slice {
        base: Box<Spanned<Expr>>,
        start: Option<Box<Spanned<Expr>>>,
        end: Option<Box<Spanned<Expr>>>,
    },
    Range {
        start: Box<Spanned<Expr>>,
        end: Box<Spanned<Expr>>,
        inclusive: bool,
    },
    Tuple(Vec<Spanned<Expr>>),
    List(Vec<Spanned<Expr>>),
    Set(Vec<Spanned<Expr>>),
    Map(Vec<(Spanned<Expr>, Spanned<Expr>)>),
    ListComp {
        elem: Box<Spanned<Expr>>,
        var: Pattern,
        iter: Box<Spanned<Expr>>,
        filter: Option<Box<Spanned<Expr>>>,
    },
    SetComp {
        elem: Box<Spanned<Expr>>,
        var: Pattern,
        iter: Box<Spanned<Expr>>,
        filter: Option<Box<Spanned<Expr>>>,
    },
    Lambda {
        params: Vec<Param>,
        body: LambdaBody,
    },
    InlineSample(Box<Spanned<Expr>>),
    Card(Box<Spanned<Expr>>),
    IfExpr {
        cond: Box<Spanned<Expr>>,
        then_expr: Box<Spanned<Expr>>,
        else_expr: Box<Spanned<Expr>>,
    },
    Prob(Box<Spanned<Expr>>),
    Realizes {
        proto: Box<Spanned<Expr>>,
        func: Box<Spanned<Expr>>,
    },
    Indiff {
        construction: Box<Spanned<Expr>>,
        ideal: Box<Spanned<Expr>>,
        simulator: Option<Box<Spanned<Expr>>>,
    },
}
