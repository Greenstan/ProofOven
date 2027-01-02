use super::expr::{Expr, UnaryOp};
use super::stmt::Stmt;
use super::types::{Param, Span, Spanned};
use serde::{Deserialize, Serialize};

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
        // Skip quoted strings (e.g. `label "in ROM(H)"`) so free-form labels never inject models.
        if bytes[i] == b'"' {
            let mut j = i + 1;
            let mut closed = false;
            while j < len {
                if bytes[j] == b'\\' && j + 1 < len {
                    j += 2;
                    continue;
                }
                if bytes[j] == b'"' {
                    j += 1;
                    closed = true;
                    break;
                }
                j += 1;
            }
            if closed {
                i = j;
                continue;
            }
            // Unclosed quote: stop scanning gracefully instead of swallowing to EOF.
            break;
        }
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
