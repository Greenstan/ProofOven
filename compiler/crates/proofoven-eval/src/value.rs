use num_bigint::{BigInt, Sign};
use proofoven_syntax::{LambdaBody, Param};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// Maximum concrete bit width allowed for `Value::Bits` allocations (2 MiB).
pub const MAX_BITS_WIDTH: usize = 1 << 24;

/// Maximum number of elements allowed when eagerly materializing a `Value::Range`.
pub const MAX_RANGE_MATERIALIZE: usize = 1_000_000;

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
    /// Directory containing the project `ProofOven.kitchen` manifest when known,
    /// used to resolve relative `allow_io_dirs` entries cleanly (Kimi:RT-4-15).
    #[serde(default)]
    pub manifest_dir: Option<String>,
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

    /// Encode the active 256-bit OS entropy seed as lowercase hex for replayable reporting.
    pub fn seed_bytes_hex(&self) -> Option<String> {
        self.seed_bytes.map(|bytes| {
            let mut s = String::with_capacity(64);
            for b in bytes {
                use fmt::Write;
                let _ = write!(&mut s, "{b:02x}");
            }
            s
        })
    }

    /// Restore an exact 256-bit OS entropy seed from a 64-character hex string.
    pub fn with_seed_bytes_hex(mut self, hex: &str) -> Result<Self, String> {
        let cleaned: String = hex
            .trim()
            .strip_prefix("0x")
            .or_else(|| hex.trim().strip_prefix("0X"))
            .unwrap_or_else(|| hex.trim())
            .chars()
            .filter(|c| *c != '_')
            .collect();
        if cleaned.len() != 64 {
            return Err(format!(
                "seed_bytes hex must be exactly 64 hex chars (32 bytes), got {}",
                cleaned.len()
            ));
        }
        let mut bytes = [0u8; 32];
        for (i, slot) in bytes.iter_mut().enumerate() {
            let pair = &cleaned[i * 2..i * 2 + 2];
            *slot = u8::from_str_radix(pair, 16)
                .map_err(|_| format!("invalid hex byte '{pair}' in seed_bytes"))?;
        }
        self.seed_bytes = Some(bytes);
        Ok(self)
    }

    /// Format a replayable CLI seed specification (`--seed-bytes <hex>` or `--seed 0x<hex>`).
    pub fn replay_seed_flag(&self) -> String {
        match self.seed_bytes_hex() {
            Some(hex) => format!("--seed-bytes {hex}"),
            None => format!("--seed 0x{:016x}", self.seed),
        }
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
            manifest_dir: None,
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
    Bits {
        width: usize,
        bytes: Vec<u8>,
    },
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
    Struct {
        name: String,
        fields: BTreeMap<String, Value>,
    },
    Range {
        start: i128,
        end: i128,
        inclusive: bool,
        step: i128,
    },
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
    /// Mask unused high bits in the MSB byte (big-endian) to exact `width` bits.
    pub fn mask_bits_msb(width: usize, bytes: &mut [u8]) {
        if width == 0 {
            for b in bytes {
                *b = 0;
            }
            return;
        }
        let rem = width % 8;
        if rem != 0 {
            if let Some(msb) = bytes.first_mut() {
                *msb &= (1u8 << rem) - 1;
            }
        }
    }

    /// Checked byte length for a bit width without `usize` wraparound.
    pub fn checked_bits_byte_len(width: usize) -> Result<usize, String> {
        if width > MAX_BITS_WIDTH {
            return Err(format!(
                "Bits(n) width out of range: {width} (must be in 0..={MAX_BITS_WIDTH})"
            ));
        }
        width
            .checked_add(7)
            .map(|w| w / 8)
            .ok_or_else(|| format!("Bits(n) width overflow: {width}"))
    }

    /// Construct an exact-width `Value::Bits` after checking `MAX_BITS_WIDTH` and masking MSB bits.
    pub fn new_bits(width: usize, mut bytes: Vec<u8>) -> Result<Self, String> {
        let expected = Self::checked_bits_byte_len(width)?;
        if bytes.len() != expected {
            return Err(format!(
                "Bits({width}) requires {expected} byte(s), got {}",
                bytes.len()
            ));
        }
        Self::mask_bits_msb(width, &mut bytes);
        Ok(Value::Bits { width, bytes })
    }

    /// Construct an exact-width `Value::Bits` from a `BigInt`, masking to the low `width` bits.
    pub fn new_bits_from_bigint(width: usize, val: &BigInt) -> Result<Self, String> {
        let nbytes = Self::checked_bits_byte_len(width)?;
        if width == 0 {
            return Ok(Value::Bits {
                width: 0,
                bytes: Vec::new(),
            });
        }
        let mask = (BigInt::from(1u8) << width) - BigInt::from(1u8);
        let masked = val & mask;
        let (_, raw) = masked.to_bytes_be();
        let mut out = vec![0u8; nbytes];
        if raw.len() >= nbytes {
            let start = raw.len() - nbytes;
            out.copy_from_slice(&raw[start..]);
        } else {
            let start = nbytes - raw.len();
            out[start..].copy_from_slice(&raw);
        }
        Self::mask_bits_msb(width, &mut out);
        Ok(Value::Bits { width, bytes: out })
    }

    /// Interpret `Value::Bits` as an unsigned big-endian `BigInt`.
    pub fn bits_to_bigint(bytes: &[u8]) -> BigInt {
        BigInt::from_bytes_be(Sign::Plus, bytes)
    }

    /// Construct a validated `Value::Range` (rejects `step == 0`).
    pub fn new_range(start: i128, end: i128, inclusive: bool, step: i128) -> Result<Self, String> {
        if step == 0 {
            return Err("range step cannot be 0".to_string());
        }
        Ok(Value::Range {
            start,
            end,
            inclusive,
            step,
        })
    }

    /// Exact element count of a range `(start, end, inclusive, step)` using overflow-safe arithmetic.
    pub fn range_len(start: i128, end: i128, inclusive: bool, step: i128) -> u128 {
        if step == 0 {
            return 0;
        }
        let span = if inclusive {
            if end < start {
                return 0;
            }
            (end as u128).wrapping_sub(start as u128).saturating_add(1)
        } else {
            if end <= start {
                return 0;
            }
            (end as u128).wrapping_sub(start as u128)
        };
        let mag = step.unsigned_abs();
        if mag == 1 {
            span
        } else {
            span.div_ceil(mag)
        }
    }

    pub fn is_range(&self) -> bool {
        matches!(self, Value::Range { .. })
            || matches!(self, Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Range"))
    }

    pub fn range_to_vec(&self) -> Result<Vec<Value>, String> {
        let (start, end, inclusive, step) = match self {
            Value::Range {
                start,
                end,
                inclusive,
                step,
            } => (*start, *end, *inclusive, *step),
            other => return Err(format!("expected Range, got {}", other.type_name())),
        };
        if step == 0 {
            return Err("range step cannot be 0".to_string());
        }
        let count = Self::range_len(start, end, inclusive, step);
        if count > MAX_RANGE_MATERIALIZE as u128 {
            return Err(format!(
                "range length {count} exceeds materialization limit ({MAX_RANGE_MATERIALIZE})"
            ));
        }
        let mut out = Vec::with_capacity(count as usize);
        if step > 0 {
            let mut cur = start;
            loop {
                let ok = if inclusive { cur <= end } else { cur < end };
                if !ok {
                    break;
                }
                if out.len() >= MAX_RANGE_MATERIALIZE {
                    return Err(format!(
                        "range length exceeds materialization limit ({MAX_RANGE_MATERIALIZE})"
                    ));
                }
                out.push(Value::Int(cur));
                match cur.checked_add(step) {
                    Some(next) => cur = next,
                    None => break,
                }
            }
        } else {
            let nonempty = if inclusive { start <= end } else { start < end };
            if nonempty {
                let mut cur = if inclusive {
                    end
                } else {
                    match end.checked_sub(1) {
                        Some(v) => v,
                        None => return Ok(out),
                    }
                };
                while cur >= start {
                    if out.len() >= MAX_RANGE_MATERIALIZE {
                        return Err(format!(
                            "range length exceeds materialization limit ({MAX_RANGE_MATERIALIZE})"
                        ));
                    }
                    out.push(Value::Int(cur));
                    match cur.checked_add(step) {
                        Some(next) => cur = next,
                        None => break,
                    }
                }
            }
        }
        Ok(out)
    }

    pub fn as_bytes_slice(&self) -> Option<&[u8]> {
        match self {
            Value::Bytes(bs) => Some(bs.as_slice()),
            Value::Bits { bytes, .. } => Some(bytes.as_slice()),
            _ => None,
        }
    }

    pub fn into_bytes(self) -> Result<Vec<u8>, String> {
        match self {
            Value::Bytes(bs) => Ok(bs),
            Value::Bits { bytes, .. } => Ok(bytes),
            Value::Byte(b) => Ok(vec![b]),
            Value::List(xs) => xs.iter().map(Value::as_u8).collect(),
            Value::Str(s) => Ok(s.into_bytes()),
            other => Err(format!("expected Bytes, got {}", other.type_name())),
        }
    }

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
            Value::Bits { width: 8, bytes } if bytes.len() == 1 => Ok(bytes[0]),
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
            Value::Bits { width: 8, bytes } if bytes.len() == 1 => Ok(bytes[0]),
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
            Value::Bits { bytes, .. } => Ok(bytes.clone()),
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
            Value::Bits { .. } => "Bits",
            Value::GfElem { .. } => "GfElem",
            Value::ModInt { .. } => "ModInt",
            Value::Matrix { .. } => "Matrix",
            Value::Lattice(_) => "Lattice",
            Value::List(_) => "List",
            Value::Tuple(_) => "Tuple",
            Value::Set(_) => "Set",
            Value::Map(_) => "Map",
            Value::Struct { .. } => "Struct",
            Value::Range { .. } => "Range",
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
            Value::Bits { width, bytes } => {
                write!(f, "0x")?;
                for b in bytes {
                    write!(f, "{b:02x}")?;
                }
                write!(f, ":{width}")
            }
            Value::GfElem { val, deg, poly } => {
                let is_default = *deg == 8 && (*poly == 0x11b || *poly == 0x1b);
                if is_default {
                    write!(f, "GF(2^{deg})(0x{val:02x})")
                } else if *deg <= 8 {
                    write!(f, "GF(2^{deg}, 0x{poly:x})(0x{val:02x})")
                } else {
                    write!(f, "GF(2^{deg}, 0x{poly:x})(0x{val:x})")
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
            Value::Struct { name, fields } => {
                write!(f, "{name} {{")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                write!(f, "}}")
            }
            Value::Range {
                start,
                end,
                inclusive,
                step,
            } => {
                let sep = if *inclusive { "..=" } else { ".." };
                if *step == 1 {
                    write!(f, "{start}{sep}{end}")
                } else if *step == -1 {
                    write!(f, "reversed({start}{sep}{end})")
                } else if *step > 1 {
                    write!(f, "{start}{sep}{end} step {step}")
                } else {
                    write!(f, "reversed({start}{sep}{end} step {})", step.unsigned_abs())
                }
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
