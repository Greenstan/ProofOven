use num_bigint::BigInt;
use proofoven_syntax::{LambdaBody, Param};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PartyView {
    pub party: String,
    pub inputs: BTreeMap<String, String>,
    pub outputs: Vec<String>,
    pub sent: Vec<(u64, String, String)>,     // (round, to, msg)
    pub received: Vec<(u64, String, String)>, // (round, from, msg)
    pub coins: Vec<(String, String)>,
    pub ro_queries: Vec<(String, String, String)>, // (oracle, input, output)
    pub state_snapshots: Vec<(u64, BTreeMap<String, String>)>,
    pub aborted: Option<String>,
}

impl PartyView {
    pub fn new(party: impl Into<String>) -> Self {
        Self {
            party: party.into(),
            inputs: BTreeMap::new(),
            outputs: Vec::new(),
            sent: Vec::new(),
            received: Vec::new(),
            coins: Vec::new(),
            ro_queries: Vec::new(),
            state_snapshots: Vec::new(),
            aborted: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TraceEvent {
    pub step: usize,
    pub round: u64,
    pub party: Option<String>,
    pub kind: String,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TestOutcome {
    pub name: String,
    pub is_property: bool,
    pub trials: usize,
    pub passed: bool,
    /// Statistical feedback (confidence interval / insufficient samples) is never a
    /// hard test failure or verdict; such tests are reported as inconclusive.
    #[serde(default)]
    pub inconclusive: bool,
    pub error: Option<String>,
    pub shrunk_counterexample: Option<String>,
    pub duration_ms: f64,
    #[serde(default)]
    pub prints: Vec<String>,
    #[serde(default)]
    pub logs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BenchOutcome {
    pub name: String,
    pub kind: String, // "time" | "bigo" | "plot"
    pub summary: String,
    pub ns_per_op: Option<f64>,
    pub empirical_bigo: Option<String>,
    pub device: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EvalOptions {
    pub seed: u64,
    /// True when the seed was supplied explicitly (e.g. CLI `--seed`), so it
    /// overrides a scenario header seed.
    #[serde(default)]
    pub seed_explicit: bool,
    pub seed_bytes: Option<[u8; 32]>,
    pub max_steps: usize,
    pub device: String,
    pub using_overrides: BTreeMap<String, String>,
    pub allow_io: bool,
    pub base_dir: Option<String>,
    pub search_dirs: Vec<String>,
    pub allow_io_dirs: Vec<String>,
    pub scenario_filter: Option<String>,
    pub input_overrides: BTreeMap<String, String>,
    pub gen_override: Option<String>,
    pub random_inputs: bool,
    pub redact_secrets: bool,
    #[serde(default)]
    pub trace_into_primitives: bool,
    /// Default property trial count (wired from `ProofOven.kitchen` `exec.property_trials`, TOOL-01).
    #[serde(default)]
    pub default_property_trials: Option<usize>,
    /// Fail closed instead of silently falling back from a failed VM bytecode
    /// compilation to the tree-walker (EVL-18).
    #[serde(default)]
    pub vm_strict: bool,
}

impl EvalOptions {
    /// Seed the evaluator's ChaCha20 CSPRNG with 256 bits of OS entropy via `rand::rngs::OsRng`.
    pub fn with_os_entropy(mut self) -> Self {
        use rand::RngCore;
        let mut bytes = [0u8; 32];
        rand::rngs::OsRng.fill_bytes(&mut bytes);
        self.seed_bytes = Some(bytes);
        self
    }
}

impl Default for EvalOptions {
    fn default() -> Self {
        Self {
            seed: 0x5052_4F4F_4630_3031,
            seed_explicit: false,
            seed_bytes: None,
            max_steps: 0,
            device: "cpu".to_string(),
            using_overrides: BTreeMap::new(),
            allow_io: true,
            base_dir: None,
            search_dirs: Vec::new(),
            allow_io_dirs: Vec::new(),
            scenario_filter: None,
            input_overrides: BTreeMap::new(),
            gen_override: None,
            random_inputs: false,
            redact_secrets: false,
            trace_into_primitives: false,
            default_property_trials: None,
            vm_strict: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum ReductionState {
    None,
    Lll(f64),
    Bkz(usize),
    Hnf,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LatticeVal {
    pub rank: usize,             // m (number of linearly independent basis rows)
    pub dim: usize,              // n (ambient dimension, m <= n)
    pub basis: Vec<BigInt>,      // row-major m x n exact integer basis
    pub modulus: Option<BigInt>, // optional q-ary tag (Lambda_q / Lambda_q^perp)
    pub reduced: ReductionState,
}

impl LatticeVal {
    pub fn rows(&self) -> Vec<Vec<BigInt>> {
        if self.rank == 0 || self.dim == 0 {
            return Vec::new();
        }
        self.basis
            .chunks_exact(self.dim)
            .take(self.rank)
            .map(|r| r.to_vec())
            .collect()
    }

    pub fn from_rows(
        rows: Vec<Vec<BigInt>>,
        modulus: Option<BigInt>,
        reduced: ReductionState,
    ) -> Self {
        let rank = rows.len();
        let dim = rows.first().map_or(0, Vec::len);
        let mut basis = Vec::with_capacity(rank * dim);
        for row in rows {
            basis.extend(row);
        }
        Self {
            rank,
            dim,
            basis,
            modulus,
            reduced,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Unit,
    Bool(bool),
    Byte(u8),
    Int(i128),
    BigInt(BigInt),
    Float(f64),
    Str(String),
    Bytes(Vec<u8>),
    GfElem {
        val: u64,
        deg: u8,
        poly: u64,
    },
    ModInt {
        val: BigInt,
        modulus: BigInt,
    },
    Matrix {
        field: Option<Box<Value>>,
        rows: usize,
        cols: usize,
        data: Vec<Value>,
    },
    Lattice(Box<LatticeVal>),
    List(Vec<Value>),
    Tuple(Vec<Value>),
    Set(Vec<Value>),
    Map(BTreeMap<String, Value>),
    Closure {
        params: Vec<Param>,
        body: LambdaBody,
        captured: BTreeMap<String, Value>,
    },
    BuiltinFn(String),
    Inverse {
        target: Box<Value>,
        wrt: Option<String>,
        remap: Option<Vec<usize>>,
        display: String,
    },
    ProtocolRef(String),
    PartyViewVal(PartyView),
}

impl Value {
    pub fn as_i128(&self) -> Result<i128, String> {
        match self {
            Value::Int(n) => Ok(*n),
            Value::Byte(b) => Ok(*b as i128),
            Value::GfElem { val, .. } => Ok(*val as i128),
            Value::ModInt { val, .. } => val
                .try_into()
                .map_err(|_| format!("ModInt {val} does not fit in i128")),
            Value::BigInt(b) => b
                .try_into()
                .map_err(|_| format!("BigInt {b} does not fit in i128")),
            other => Err(format!("expected Int, got {}", other.type_name())),
        }
    }

    /// Lossy low-byte conversion preserved for `Bits(8)` width coercion.
    pub fn as_u8_wrapping(&self) -> Result<u8, String> {
        match self {
            Value::Byte(b) => Ok(*b),
            Value::Int(n) => Ok((*n & 0xFF) as u8),
            Value::GfElem { val, .. } => Ok((*val & 0xFF) as u8),
            Value::BigInt(b) => {
                use num_traits::ToPrimitive;
                let m = BigInt::from(256);
                let r = b % &m;
                let norm = if num_traits::Signed::is_negative(&r) { r + m } else { r };
                Ok(norm.to_u8().unwrap_or(0))
            }
            Value::ModInt { val, .. } => {
                use num_traits::ToPrimitive;
                let m = BigInt::from(256);
                let r = val % &m;
                let norm = if num_traits::Signed::is_negative(&r) { r + m } else { r };
                Ok(norm.to_u8().unwrap_or(0))
            }
            other => Err(format!("expected Byte/Int, got {}", other.type_name())),
        }
    }

    pub fn as_u8(&self) -> Result<u8, String> {
        match self {
            Value::Byte(b) => Ok(*b),
            Value::Int(n) if (0..=255).contains(n) => Ok(*n as u8),
            Value::Int(n) => Err(format!(
                "Byte value out of range: {n} is not in 0..=255"
            )),
            Value::GfElem { val, .. } if (0..=255).contains(val) => Ok(*val as u8),
            Value::GfElem { val, .. } => Err(format!(
                "Byte value out of range: field element {val} is not in 0..=255"
            )),
            Value::BigInt(b) => {
                use num_traits::ToPrimitive;
                b.to_u8().ok_or_else(|| {
                    format!("Byte value out of range: {b} is not in 0..=255")
                })
            }
            Value::ModInt { val, .. } => {
                use num_traits::ToPrimitive;
                val.to_u8().ok_or_else(|| {
                    format!("Byte value out of range: {val} is not in 0..=255")
                })
            }
            other => Err(format!("expected Byte/Int, got {}", other.type_name())),
        }
    }

    pub fn as_bool(&self) -> Result<bool, String> {
        match self {
            Value::Bool(b) => Ok(*b),
            other => Err(format!("expected Bool, got {}", other.type_name())),
        }
    }

    pub fn as_str(&self) -> Result<&str, String> {
        match self {
            Value::Str(s) => Ok(s.as_str()),
            other => Err(format!("expected Str, got {}", other.type_name())),
        }
    }

    pub fn as_bytes(&self) -> Result<Vec<u8>, String> {
        match self {
            Value::Bytes(b) => Ok(b.clone()),
            Value::Byte(b) => Ok(vec![*b]),
            Value::List(xs) => xs.iter().map(Value::as_u8).collect(),
            Value::Str(s) => Ok(s.as_bytes().to_vec()),
            other => Err(format!("expected Bytes, got {}", other.type_name())),
        }
    }

    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Unit => "Unit",
            Value::Bool(_) => "Bool",
            Value::Byte(_) => "Byte",
            Value::Int(_) => "Int",
            Value::BigInt(_) => "BigInt",
            Value::Float(_) => "Float",
            Value::Str(_) => "Str",
            Value::Bytes(_) => "Bytes",
            Value::GfElem { .. } => "GfElem",
            Value::ModInt { .. } => "ModInt",
            Value::Matrix { .. } => "Matrix",
            Value::Lattice(_) => "Lattice",
            Value::List(_) => "List",
            Value::Tuple(_) => "Tuple",
            Value::Set(_) => "Set",
            Value::Map(_) => "Map",
            Value::Closure { .. } | Value::BuiltinFn(_) => "Fn",
            Value::Inverse { .. } => "Inverse",
            Value::ProtocolRef(_) => "Protocol",
            Value::PartyViewVal(_) => "PartyView",
        }
    }

    pub fn to_display_string(&self) -> String {
        format!("{self}")
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Unit => write!(f, "()"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Byte(b) => write!(f, "0x{b:02x}"),
            Value::Int(n) => write!(f, "{n}"),
            Value::BigInt(b) => write!(f, "{b}"),
            Value::Float(x) => write!(f, "{x}"),
            Value::Str(s) => write!(f, "\"{s}\""),
            Value::Bytes(bs) => {
                write!(f, "0x")?;
                for b in bs {
                    write!(f, "{b:02x}")?;
                }
                Ok(())
            }
            Value::GfElem { val, deg, .. } => {
                if *deg <= 8 {
                    write!(f, "GF(2^{deg})(0x{val:02x})")
                } else {
                    write!(f, "GF(2^{deg})(0x{val:x})")
                }
            }
            Value::ModInt { val, modulus } => write!(f, "{val} (mod {modulus})"),
            Value::Matrix {
                rows, cols, data, ..
            } => {
                write!(f, "[")?;
                for r in 0..*rows {
                    if r > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "[")?;
                    for c in 0..*cols {
                        if c > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}", data[r * cols + c])?;
                    }
                    write!(f, "]")?;
                }
                write!(f, "]")
            }
            Value::Lattice(l) => {
                write!(f, "Lattice(rank={}, dim={}", l.rank, l.dim)?;
                if let Some(q) = &l.modulus {
                    write!(f, ", q={q}")?;
                }
                match l.reduced {
                    ReductionState::None => {}
                    ReductionState::Lll(d) => write!(f, ", LLL({d})")?,
                    ReductionState::Bkz(b) => write!(f, ", BKZ({b})")?,
                    ReductionState::Hnf => write!(f, ", HNF")?,
                }
                write!(f, ")")
            }
            Value::List(xs) => {
                write!(f, "[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{x}")?;
                }
                write!(f, "]")
            }
            Value::Tuple(xs) => {
                write!(f, "(")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{x}")?;
                }
                write!(f, ")")
            }
            Value::Set(xs) => {
                write!(f, "{{")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{x}")?;
                }
                write!(f, "}}")
            }
            Value::Map(m) => {
                if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Range") {
                    let start = m.get("start").and_then(|v| v.as_i128().ok()).unwrap_or(0);
                    let end = m.get("end").and_then(|v| v.as_i128().ok()).unwrap_or(0);
                    let inc = m
                        .get("inclusive")
                        .and_then(|v| v.as_bool().ok())
                        .unwrap_or(false);
                    let rev = m
                        .get("reversed")
                        .and_then(|v| v.as_bool().ok())
                        .unwrap_or(false);
                    let sep = if inc { "..=" } else { ".." };
                    if rev {
                        return write!(f, "reversed({start}{sep}{end})");
                    } else {
                        return write!(f, "{start}{sep}{end}");
                    }
                }
                if matches!(m.get("__stat"), Some(Value::Str(t)) if t == "StatisticalEstimate") {
                    let num = |k: &str| {
                        m.get(k)
                            .and_then(|v| match v {
                                Value::Float(x) => Some(*x),
                                Value::Int(n) => Some(*n as f64),
                                _ => None,
                            })
                            .unwrap_or(0.0)
                    };
                    let conf = num("confidence") * 100.0;
                    let trials = m
                        .get("trials")
                        .and_then(|v| v.as_i128().ok())
                        .unwrap_or(0);
                    let sufficient = m
                        .get("sufficient")
                        .and_then(|v| v.as_bool().ok())
                        .unwrap_or(true);
                    write!(
                        f,
                        "{:.6} ({:.0}% CI [{:.6}, {:.6}], trials={}{})",
                        num("estimate"),
                        conf,
                        num("lower"),
                        num("upper"),
                        trials,
                        if sufficient { "" } else { ", insufficient samples" }
                    )?;
                    return Ok(());
                }
                write!(f, "{{")?;
                for (i, (k, v)) in m.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                write!(f, "}}")
            }
            Value::Closure { .. } => write!(f, "<closure>"),
            Value::BuiltinFn(n) => write!(f, "<fn {n}>"),
            Value::Inverse { display, .. } => write!(f, "<inverse {display}>"),
            Value::ProtocolRef(n) => write!(f, "<protocol {n}>"),
            Value::PartyViewVal(v) => write!(
                f,
                "PartyView({}, outputs={}, sent={}, recv={})",
                v.party,
                v.outputs.len(),
                v.sent.len(),
                v.received.len()
            ),
        }
    }
}

#[derive(Debug, Clone)]
pub struct EvalReport {
    pub last_value: Value,
    pub prints: Vec<String>,
    pub logs: Vec<String>,
    pub party_views: BTreeMap<String, PartyView>,
    pub trace: Vec<TraceEvent>,
    pub test_outcomes: Vec<TestOutcome>,
    pub bench_outcomes: Vec<BenchOutcome>,
    pub op_count: u64,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SweepReport {
    pub runs: usize,
    pub passed: usize,
    pub failed: usize,
    pub mean_ops: f64,
    pub duration_ms: f64,
    pub throughput_per_sec: f64,
}
