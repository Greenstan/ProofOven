//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness certificates for
//! hand-written `decrypt` methods.
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3Correct.lean` 1-to-1:
//! deep-embedded core expression AST, exact interpreter, finite-domain checker,
//! algebraic shape checker, strict JSON verifier, BLAKE3 digest, and Lean emitter.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const CORE_V3_CORRECT_SCHEMA_VERSION: u32 = 3;
pub const CORE_V3_CORRECT_KIND: &str = "correctness";
pub const CORRECT_MAX_EXHAUSTIVE: u128 = 100_000;
pub const MAX_CORRECT_EXPR_DEPTH: usize = 512;
pub const MAX_CORRECT_EXPR_NODES: usize = 250_000;
pub const MAX_CORRECT_LIST_LEN: u64 = 10_000;
/// Uniform Lean-safe exhaustive list-length cap matching `CoreV3Correct.lean::MAX_EXHAUSTIVE_LIST_LEN` (`RT3-2-3`).
pub const MAX_EXHAUSTIVE_LIST_LEN: u64 = 64;
pub const MAX_CORRECT_SHIFT_BITS: usize = 4_096;

// ============================================================================
// 1. Core AST (1-to-1 mirror of CoreV3Correct.lean)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CVal {
    Nat(BigUint),
    Bool(bool),
    Pair(Box<CVal>, Box<CVal>),
    List(Vec<CVal>),
    Err,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CDomain {
    Nat(u64),
    Bool,
    Pair(Box<CDomain>, Box<CDomain>),
    ListOf(Box<CDomain>, Option<u64>),
    AnyNat,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CExpr {
    Var(String),
    NatLit(u64),
    BoolLit(bool),
    Pair(Box<CExpr>, Box<CExpr>),
    Fst(Box<CExpr>),
    Snd(Box<CExpr>),
    ListNil,
    ListCons(Box<CExpr>, Box<CExpr>),
    MapList { var: String, list: Box<CExpr>, body: Box<CExpr> },
    MapRange { var: String, bound: Box<CExpr>, body: Box<CExpr> },
    ZipMap {
        var_a: String,
        var_b: String,
        list_a: Box<CExpr>,
        list_b: Box<CExpr>,
        body: Box<CExpr>,
    },
    Len(Box<CExpr>),
    Index(Box<CExpr>, Box<CExpr>),
    Add(Box<CExpr>, Box<CExpr>),
    Sub(Box<CExpr>, Box<CExpr>),
    Mul(Box<CExpr>, Box<CExpr>),
    Mod(Box<CExpr>, Box<CExpr>),
    Xor(Box<CExpr>, Box<CExpr>),
    BitAnd(Box<CExpr>, Box<CExpr>),
    BitOr(Box<CExpr>, Box<CExpr>),
    Shl(Box<CExpr>, Box<CExpr>),
    Shr(Box<CExpr>, Box<CExpr>),
    Eq(Box<CExpr>, Box<CExpr>),
    Lt(Box<CExpr>, Box<CExpr>),
    Le(Box<CExpr>, Box<CExpr>),
    BNot(Box<CExpr>),
    BAnd(Box<CExpr>, Box<CExpr>),
    BOr(Box<CExpr>, Box<CExpr>),
    Ite(Box<CExpr>, Box<CExpr>, Box<CExpr>),
    LetIn { name: String, value: Box<CExpr>, body: Box<CExpr> },
    ModAdd(Box<CExpr>, Box<CExpr>, u64),
    ModSub(Box<CExpr>, Box<CExpr>, u64),
    RotList { left: bool, list: Box<CExpr>, amount: Box<CExpr> },
    ReverseList(Box<CExpr>),
    NatList(Vec<u64>),
    Err,
}

/// Per-step Tier C inverse derivation rule (Spec 13 §7.3 → Step 7).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum DerivedRule {
    XorScalar { other: CExpr },
    XorList { other: CExpr },
    AddMod { q: u64, other: CExpr, lhs_data: bool },
    SubMod { q: u64, other: CExpr, lhs_data: bool },
    MapList { inner: Box<DerivedRule> },
    RotList { left: bool, amount: CExpr },
    ReverseList,
    Permute { perm: Vec<u64>, inv: Vec<u64> },
    Sbox { table: Vec<u64>, inv_table: Vec<u64> },
    Feistel { f: CExpr },
    SwapPair,
    Loop { values: Vec<u64>, var: String, body: Vec<DerivedRule> },
    Unsupported,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CCMethod {
    pub params: Vec<String>,
    pub body: CExpr,
    pub precondition: Option<CExpr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CCKind {
    SymEnc,
    BlockCipher,
    Pke,
    Kem,
    Codec,
}
impl CCKind {
    pub fn as_lean(self) -> &'static str {
        match self {
            CCKind::SymEnc => ".symEnc",
            CCKind::BlockCipher => ".blockCipher",
            CCKind::Pke => ".pke",
            CCKind::Kem => ".kem",
            CCKind::Codec => ".codec",
        }
    }

    /// Canonical label match for `ProofCertificateV3Correct.scheme_kind` (`W1-P2-05`).
    pub fn matches_label(self, label: &str) -> bool {
        match self {
            CCKind::SymEnc => label == "SymEnc",
            CCKind::BlockCipher => label == "BlockCipher",
            CCKind::Pke => label == "PKE" || label == "Pke",
            CCKind::Kem => label == "KEM" || label == "Kem",
            CCKind::Codec => label == "Codec",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CCScheme {
    pub scheme_name: String,
    pub kind: CCKind,
    pub key_domain: CDomain,
    pub msg_domain: CDomain,
    pub encrypt: CCMethod,
    pub decrypt: CCMethod,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CorrectProof {
    Exhaustive,
    XorScalar,
    XorListScalarKey,
    XorZipKey,
    AddModScalar(u64),
    AddModListScalarKey(u64),
    AddModZipKey(u64),
    Derived { rules: Vec<DerivedRule> },
}
impl CorrectProof {
    pub fn kind_label(&self) -> &'static str {
        match self {
            CorrectProof::Exhaustive => "exhaustive",
            CorrectProof::XorScalar => "xor_scalar",
            CorrectProof::XorListScalarKey => "xor_list_scalar_key",
            CorrectProof::XorZipKey => "xor_zip_key",
            CorrectProof::AddModScalar(_) => "add_mod_scalar",
            CorrectProof::AddModListScalarKey(_) => "add_mod_list_scalar_key",
            CorrectProof::AddModZipKey(_) => "add_mod_zip_key",
            CorrectProof::Derived { .. } => "derived_steps",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Correct {
    pub schema_version: u32,
    pub kind: String,
    pub theorem_name: String,
    pub scheme_name: String,
    pub scheme_kind: String,
    pub core_blake3: String,
    pub core: CCScheme,
    pub proof: CorrectProof,
}

#[derive(Serialize)]
struct CorrectDigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    scheme_name: &'a str,
    scheme_kind: &'a str,
    core: &'a CCScheme,
    proof: &'a CorrectProof,
}

pub fn compute_correct_cert_v3_blake3(cert: &ProofCertificateV3Correct) -> String {
    let payload = CorrectDigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        scheme_kind: &cert.scheme_kind,
        core: &cert.core,
        proof: &cert.proof,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Correct.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

impl ProofCertificateV3Correct {
    pub fn seal_core_blake3(&mut self) {
        self.core_blake3 = compute_correct_cert_v3_blake3(self);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Correct {
    pub accepted: bool,
    pub core_blake3: String,
    pub theorem_name: String,
    pub proof_kind: String,
    pub error: Option<String>,
}

impl CertCheckResultV3Correct {
    fn accept(core_blake3: String, theorem_name: String, proof_kind: &str) -> Self {
        Self {
            accepted: true,
            core_blake3,
            theorem_name,
            proof_kind: proof_kind.to_string(),
            error: None,
        }
    }
    fn reject(
        core_blake3: String,
        theorem_name: String,
        proof_kind: &str,
        error: impl Into<String>,
    ) -> Self {
        Self {
            accepted: false,
            core_blake3,
            theorem_name,
            proof_kind: proof_kind.to_string(),
            error: Some(error.into()),
        }
    }
}

// ============================================================================
// 2. Exact Interpreter (mirror of evalExpr / evalMethod / evalPre)
// ============================================================================

type Env = BTreeMap<String, CVal>;

fn env_set(mut env: Env, k: &str, v: CVal) -> Env {
    env.insert(k.to_string(), v);
    env
}
fn env_get(env: &Env, k: &str) -> CVal {
    env.get(k).cloned().unwrap_or(CVal::Err)
}
fn bind_params(params: &[String], args: &[CVal], mut env: Env) -> Env {
    for (p, a) in params.iter().zip(args.iter()) {
        env.insert(p.clone(), a.clone());
    }
    env
}
/// Resource-bounded exact evaluator returning `Err(...)` (distinct from `CVal::Err`!)
/// whenever an execution resource limit (e.g. `MapRange` / list length exceeding
/// `MAX_CORRECT_LIST_LEN`) is hit (`W1-P2-03`).
///
/// Propagating `Err` prevents `CExpr::Eq(MapRange("i", NatLit(10001), ...), CExpr::Err)`
/// from ever observing a forged `CVal::Err` and evaluating to `Bool(true)`.
pub fn eval_c_expr_checked(env: &Env, expr: &CExpr) -> Result<CVal, String> {
    match expr {
        CExpr::Var(name) => Ok(env_get(env, name)),
        CExpr::NatLit(n) => Ok(CVal::Nat(BigUint::from(*n))),
        CExpr::BoolLit(b) => Ok(CVal::Bool(*b)),
        CExpr::Pair(a, b) => Ok(CVal::Pair(
            Box::new(eval_c_expr_checked(env, a)?),
            Box::new(eval_c_expr_checked(env, b)?),
        )),
        CExpr::Fst(e) => match eval_c_expr_checked(env, e)? {
            CVal::Pair(x, _) => Ok(*x),
            _ => Ok(CVal::Err),
        },
        CExpr::Snd(e) => match eval_c_expr_checked(env, e)? {
            CVal::Pair(_, y) => Ok(*y),
            _ => Ok(CVal::Err),
        },
        CExpr::ListNil => Ok(CVal::List(Vec::new())),
        CExpr::ListCons(h, t) => {
            let hv = eval_c_expr_checked(env, h)?;
            match eval_c_expr_checked(env, t)? {
                CVal::List(mut xs) => {
                    if xs.len() as u64 >= MAX_CORRECT_LIST_LEN {
                        return Err(format!(
                            "ListCons resulting length exceeds MAX_CORRECT_LIST_LEN ({})",
                            MAX_CORRECT_LIST_LEN
                        ));
                    }
                    xs.insert(0, hv);
                    Ok(CVal::List(xs))
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::MapList { var, list, body } => match eval_c_expr_checked(env, list)? {
            CVal::List(xs) => {
                if xs.len() as u64 > MAX_CORRECT_LIST_LEN {
                    return Err(format!(
                        "MapList length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                        xs.len(),
                        MAX_CORRECT_LIST_LEN
                    ));
                }
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(eval_c_expr_checked(&env_set(env.clone(), var, x), body)?);
                }
                Ok(CVal::List(out))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::MapRange { var, bound, body } => match eval_c_expr_checked(env, bound)? {
            // AUD-COR-44 / W1-P2-03: Exceeding MAX_CORRECT_LIST_LEN MUST reject verification
            // via hard Err, NEVER collapse into CVal::Err (which Eq(..., Err) could observe!).
            CVal::Nat(n) => match n.to_u64() {
                Some(len) if len <= MAX_CORRECT_LIST_LEN => {
                    let mut out = Vec::with_capacity(len as usize);
                    for i in 0..len {
                        let e1 = env_set(env.clone(), var, CVal::Nat(BigUint::from(i)));
                        out.push(eval_c_expr_checked(&e1, body)?);
                    }
                    Ok(CVal::List(out))
                }
                _ => Err(format!(
                    "MapRange bound {} exceeds MAX_CORRECT_LIST_LEN ({})",
                    n, MAX_CORRECT_LIST_LEN
                )),
            },
            _ => Ok(CVal::Err),
        },
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => match (
            eval_c_expr_checked(env, list_a)?,
            eval_c_expr_checked(env, list_b)?,
        ) {
            (CVal::List(xs), CVal::List(ys)) => {
                let len = xs.len().min(ys.len());
                if len as u64 > MAX_CORRECT_LIST_LEN {
                    return Err(format!(
                        "ZipMap length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                        len, MAX_CORRECT_LIST_LEN
                    ));
                }
                let mut out = Vec::with_capacity(len);
                for (a, b) in xs.into_iter().zip(ys.into_iter()) {
                    let e1 = env_set(env.clone(), var_a, a);
                    let e2 = env_set(e1, var_b, b);
                    out.push(eval_c_expr_checked(&e2, body)?);
                }
                Ok(CVal::List(out))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Len(e) => match eval_c_expr_checked(env, e)? {
            CVal::List(xs) => Ok(CVal::Nat(BigUint::from(xs.len()))),
            _ => Ok(CVal::Err),
        },
        CExpr::Index(e, i) => match (eval_c_expr_checked(env, e)?, eval_c_expr_checked(env, i)?) {
            (CVal::List(xs), CVal::Nat(idx)) => Ok(idx
                .to_usize()
                .and_then(|u| xs.get(u).cloned())
                .unwrap_or(CVal::Err)),
            _ => Ok(CVal::Err),
        },
        CExpr::Add(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x + y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Sub(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if x >= y {
                    Ok(CVal::Nat(x - y))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Mul(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x * y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Mod(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if y.is_zero() {
                    Ok(CVal::Err)
                } else {
                    Ok(CVal::Nat(x % y))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Xor(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x ^ y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BitAnd(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x & y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BitOr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x | y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Shl(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            // RT-W1-6: Exact 128-bit masked shift-left matching `CoreV3Correct.lean:225-228` 1-to-1.
            (CVal::Nat(x), CVal::Nat(y)) => {
                if let Some(s) = y.to_usize()
                    && s < 128
                {
                    let mask = (BigUint::one() << 128usize) - BigUint::one();
                    Ok(CVal::Nat((x << s) & mask))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Shr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            // RT-W1-6: Exact 128-bit masked shift-right matching `CoreV3Correct.lean:230-233` 1-to-1.
            (CVal::Nat(x), CVal::Nat(y)) => {
                if let Some(s) = y.to_usize()
                    && s < 128
                {
                    let mask = (BigUint::one() << 128usize) - BigUint::one();
                    Ok(CVal::Nat((x & mask) >> s))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Eq(a, b) => {
            let va = eval_c_expr_checked(env, a)?;
            let vb = eval_c_expr_checked(env, b)?;
            Ok(CVal::Bool(va == vb))
        }
        CExpr::Lt(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Bool(x < y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Le(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Bool(x <= y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BNot(e) => match eval_c_expr_checked(env, e)? {
            CVal::Bool(b) => Ok(CVal::Bool(!b)),
            _ => Ok(CVal::Err),
        },
        CExpr::BAnd(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Bool(x), CVal::Bool(y)) => Ok(CVal::Bool(x && y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BOr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Bool(x), CVal::Bool(y)) => Ok(CVal::Bool(x || y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Ite(c, t, f) => match eval_c_expr_checked(env, c)? {
            CVal::Bool(true) => eval_c_expr_checked(env, t),
            CVal::Bool(false) => eval_c_expr_checked(env, f),
            _ => Ok(CVal::Err),
        },
        CExpr::LetIn { name, value, body } => {
            let v = eval_c_expr_checked(env, value)?;
            eval_c_expr_checked(&env_set(env.clone(), name, v), body)
        }
        CExpr::ModAdd(a, b, q) => {
            match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
                (CVal::Nat(x), CVal::Nat(y)) => {
                    if *q == 0 {
                        Ok(CVal::Err)
                    } else {
                        let qb = BigUint::from(*q);
                        Ok(CVal::Nat((x + y) % qb))
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::ModSub(a, b, q) => {
            match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
                (CVal::Nat(x), CVal::Nat(y)) => {
                    if *q == 0 {
                        Ok(CVal::Err)
                    } else {
                        let qb = BigUint::from(*q);
                        let ym = y % &qb;
                        Ok(CVal::Nat((x + &qb - ym) % qb))
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::NatList(xs) => {
            if xs.len() as u64 > MAX_CORRECT_LIST_LEN {
                return Err(format!(
                    "NatList length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                    xs.len(),
                    MAX_CORRECT_LIST_LEN
                ));
            }
            Ok(CVal::List(
                xs.iter().map(|&n| CVal::Nat(BigUint::from(n))).collect(),
            ))
        }
        CExpr::RotList { left, list, amount } => {
            match (
                eval_c_expr_checked(env, list)?,
                eval_c_expr_checked(env, amount)?,
            ) {
                (CVal::List(xs), CVal::Nat(k)) => {
                    if xs.len() <= 1 {
                        Ok(CVal::List(xs))
                    } else {
                        let len = BigUint::from(xs.len());
                        let rem = (k % len).to_usize().unwrap_or(0);
                        if *left {
                            let mut out = xs[rem..].to_vec();
                            out.extend_from_slice(&xs[..rem]);
                            Ok(CVal::List(out))
                        } else {
                            let n = xs.len() - rem;
                            let mut out = xs[n..].to_vec();
                            out.extend_from_slice(&xs[..n]);
                            Ok(CVal::List(out))
                        }
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::ReverseList(e) => match eval_c_expr_checked(env, e)? {
            CVal::List(mut xs) => {
                xs.reverse();
                Ok(CVal::List(xs))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Err => Ok(CVal::Err),
    }
}

pub fn eval_c_expr(env: &Env, expr: &CExpr) -> CVal {
    eval_c_expr_checked(env, expr).unwrap_or(CVal::Err)
}

pub fn eval_c_method_checked(m: &CCMethod, args: &[CVal]) -> Result<CVal, String> {
    let env = bind_params(&m.params, args, Env::new());
    eval_c_expr_checked(&env, &m.body)
}

pub fn eval_c_method(m: &CCMethod, args: &[CVal]) -> CVal {
    eval_c_method_checked(m, args).unwrap_or(CVal::Err)
}

pub fn eval_c_pre_checked(m: &CCMethod, args: &[CVal]) -> Result<bool, String> {
    match &m.precondition {
        None => Ok(true),
        Some(e) => {
            let env = bind_params(&m.params, args, Env::new());
            Ok(eval_c_expr_checked(&env, e)? == CVal::Bool(true))
        }
    }
}

pub fn eval_c_pre(m: &CCMethod, args: &[CVal]) -> bool {
    eval_c_pre_checked(m, args).unwrap_or(false)
}

// ============================================================================
// 3. Domains, Finite Enumeration, Proof Shape Checker
// ============================================================================

fn domain_nat_only(d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(b) if *b > 0) || matches!(d, CDomain::AnyNat)
}
fn domain_nat_below(q: u64, d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(bound) if *bound > 0 && *bound <= q)
}
fn domain_is_list_nat(d: &CDomain) -> bool {
    matches!(d, CDomain::ListOf(elem, _) if domain_nat_only(elem))
}
fn domain_list_below(q: u64, d: &CDomain) -> bool {
    match d {
        CDomain::ListOf(elem, _) => domain_nat_below(q, elem),
        _ => false,
    }
}
fn kind_ok(s: &CCScheme) -> bool {
    matches!(s.kind, CCKind::SymEnc | CCKind::BlockCipher | CCKind::Codec)
}
fn params_ok(s: &CCScheme) -> bool {
    s.encrypt.params == vec!["m".to_string(), "k".to_string()]
        && s.decrypt.params == vec!["c".to_string(), "k".to_string()]
}
fn no_pre(s: &CCScheme) -> bool {
    s.encrypt.precondition.is_none() && s.decrypt.precondition.is_none()
}
fn body_xor(e: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    *e == CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()))
        || *e == CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()))
}
fn body_map_list_xor(e: &CExpr, list_e: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    let body1 = CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let body2 = CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()));
    *e == CExpr::MapList {
        var: "x".to_string(),
        list: Box::new(list_e.clone()),
        body: Box::new(body1),
    } || *e == CExpr::MapList {
        var: "x".to_string(),
        list: Box::new(list_e.clone()),
        body: Box::new(body2),
    }
}
fn body_zip_map_xor(e: &CExpr, la: &CExpr, lb: &CExpr, a: &CExpr, b: &CExpr) -> bool {
    let body1 = CExpr::Xor(Box::new(a.clone()), Box::new(b.clone()));
    let body2 = CExpr::Xor(Box::new(b.clone()), Box::new(a.clone()));
    *e == CExpr::ZipMap {
        var_a: "x".to_string(),
        var_b: "y".to_string(),
        list_a: Box::new(la.clone()),
        list_b: Box::new(lb.clone()),
        body: Box::new(body1),
    } || *e == CExpr::ZipMap {
        var_a: "x".to_string(),
        var_b: "y".to_string(),
        list_a: Box::new(la.clone()),
        list_b: Box::new(lb.clone()),
        body: Box::new(body2),
    }
}
fn key_list_nat_and_msg_list_nat_same_len(s: &CCScheme) -> bool {
    match (&s.key_domain, &s.msg_domain) {
        (CDomain::ListOf(ek, Some(n)), CDomain::ListOf(em, Some(m))) => {
            domain_nat_only(ek) && domain_nat_only(em) && n == m
        }
        _ => false,
    }
}
fn key_list_nat_and_msg_list_below_same_len(q: u64, s: &CCScheme) -> bool {
    match (&s.key_domain, &s.msg_domain) {
        (CDomain::ListOf(ek, Some(n)), CDomain::ListOf(em, Some(m))) => {
            domain_nat_only(ek) && domain_nat_below(q, em) && n == m
        }
        _ => false,
    }
}
fn msg_list_nat(s: &CCScheme) -> bool {
    domain_is_list_nat(&s.msg_domain)
}
fn msg_list_below(q: u64, s: &CCScheme) -> bool {
    domain_list_below(q, &s.msg_domain)
}

fn list_cartesian(vals: &[CVal], n: u64) -> Option<Vec<Vec<CVal>>> {
    // AUD-COR-42 / RT3-2-3: Fail closed (`None`) instead of returning empty `Vec` when
    // `n > MAX_EXHAUSTIVE_LIST_LEN` or when the element domain is empty (exact Lean parity).
    if vals.is_empty() || n > MAX_EXHAUSTIVE_LIST_LEN {
        return None;
    }
    let mut acc = vec![Vec::new()];
    for _ in 0..n {
        let next_len = (acc.len() as u128).checked_mul(vals.len() as u128)?;
        if next_len > CORRECT_MAX_EXHAUSTIVE {
            return None;
        }
        let mut next = Vec::with_capacity(next_len as usize);
        for tail in &acc {
            for x in vals {
                let mut row = Vec::with_capacity(tail.len() + 1);
                row.push(x.clone());
                row.extend(tail.iter().cloned());
                next.push(row);
            }
        }
        acc = next;
    }
    Some(acc)
}

fn finite_values(d: &CDomain) -> Option<Vec<CVal>> {
    match d {
        // R2-LEAN-06: Reject empty domain `CDomain::Nat(0)`.
        CDomain::Nat(0) => None,
        CDomain::Nat(bound) => Some((0..*bound).map(|n| CVal::Nat(BigUint::from(n))).collect()),
        CDomain::Bool => Some(vec![CVal::Bool(false), CVal::Bool(true)]),
        CDomain::Pair(a, b) => {
            let xs = finite_values(a)?;
            let ys = finite_values(b)?;
            let prod = (xs.len() as u128).checked_mul(ys.len() as u128)?;
            if prod > CORRECT_MAX_EXHAUSTIVE {
                return None;
            }
            let mut out = Vec::with_capacity(prod as usize);
            for x in xs {
                for y in &ys {
                    out.push(CVal::Pair(Box::new(x.clone()), Box::new(y.clone())));
                }
            }
            Some(out)
        }
        CDomain::ListOf(elem, Some(n)) => {
            if *n > MAX_EXHAUSTIVE_LIST_LEN {
                return None;
            }
            let xs = finite_values(elem)?;
            let rows = list_cartesian(&xs, *n)?;
            Some(rows.into_iter().map(CVal::List).collect())
        }
        CDomain::ListOf(_, None) | CDomain::AnyNat => None,
    }
}

fn domain_size_capped(cap: u128, d: &CDomain) -> Option<u128> {
    match d {
        // R2-LEAN-06: Reject empty domain `CDomain::Nat(0)`.
        CDomain::Nat(0) => None,
        CDomain::Nat(bound) => {
            let b = *bound as u128;
            if b <= cap { Some(b) } else { None }
        }
        CDomain::Bool => {
            if 2 <= cap { Some(2) } else { None }
        }
        CDomain::Pair(a, b) => {
            let sa = domain_size_capped(cap, a)?;
            let sb = domain_size_capped(cap, b)?;
            let p = sa.checked_mul(sb)?;
            if p <= cap { Some(p) } else { None }
        }
        CDomain::ListOf(elem, Some(n)) => {
            // AUD-COR-42 / AUD-COR-44 / RT3-2-3: Enforce uniform Lean-safe exhaustive list-length cap
            // (`MAX_EXHAUSTIVE_LIST_LEN = 64`) and handle `se == 1` in O(1), matching `CoreV3Correct.lean` 1-to-1.
            if *n > MAX_EXHAUSTIVE_LIST_LEN {
                return None;
            }
            let se = domain_size_capped(cap, elem)?;
            if se == 0 {
                return None;
            }
            if se == 1 {
                return if 1 <= cap { Some(1) } else { None };
            }
            let mut p = 1u128;
            for _ in 0..*n {
                p = p.checked_mul(se)?;
                if p > cap {
                    return None;
                }
            }
            if p <= cap { Some(p) } else { None }
        }
        CDomain::ListOf(_, None) | CDomain::AnyNat => None,
    }
}

/// Decidable domain membership check mirroring `CoreV3Correct.lean::domainHoldsBool` (`W1-P2-04`).
fn domain_holds_bool(d: &CDomain, v: &CVal) -> bool {
    match (d, v) {
        (CDomain::Nat(bound), CVal::Nat(n)) => n < &BigUint::from(*bound),
        (CDomain::Bool, CVal::Bool(_)) => true,
        (CDomain::Pair(a, b), CVal::Pair(x, y)) => domain_holds_bool(a, x) && domain_holds_bool(b, y),
        (CDomain::ListOf(elem, None), CVal::List(xs)) => {
            xs.iter().all(|x| domain_holds_bool(elem, x))
        }
        (CDomain::ListOf(elem, Some(n)), CVal::List(xs)) => {
            (xs.len() as u64) == *n && xs.iter().all(|x| domain_holds_bool(elem, x))
        }
        (CDomain::AnyNat, CVal::Nat(_)) => true,
        _ => false,
    }
}

/// Returns `true` iff `expr` contains a `Shl` or `Shr` node, mirroring
/// `CoreV3Correct.lean::exprHasShift` (`W1-P2-04`).
fn expr_has_shift(expr: &CExpr) -> bool {
    match expr {
        CExpr::Shl(_, _) | CExpr::Shr(_, _) => true,
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => expr_has_shift(a) || expr_has_shift(b),
        CExpr::RotList { list, amount, .. } => expr_has_shift(list) || expr_has_shift(amount),
        CExpr::Fst(e)
        | CExpr::Snd(e)
        | CExpr::Len(e)
        | CExpr::BNot(e)
        | CExpr::ReverseList(e) => expr_has_shift(e),
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            expr_has_shift(list) || expr_has_shift(body)
        }
        CExpr::LetIn { value, body, .. } => expr_has_shift(value) || expr_has_shift(body),
        CExpr::ZipMap {
            list_a,
            list_b,
            body,
            ..
        } => expr_has_shift(list_a) || expr_has_shift(list_b) || expr_has_shift(body),
        CExpr::Ite(c, t, f) => expr_has_shift(c) || expr_has_shift(t) || expr_has_shift(f),
        CExpr::Var(_)
        | CExpr::NatLit(_)
        | CExpr::BoolLit(_)
        | CExpr::ListNil
        | CExpr::NatList(_)
        | CExpr::Err => false,
    }
}

fn check_pair_exhaustive(s: &CCScheme, k: &CVal, m: &CVal) -> bool {
    // DEEP-KRN-11 / W1-P2-02 / W1-P2-03 / W1-P2-04:
    // - A failing precondition or resource-limit error MUST reject verification.
    // - If `encrypt.body` uses bit-shifts, ciphertext `c` MUST stay within `msg_domain`
    //   (1-to-1 mirror of `CoreV3Correct.lean::checkPairExhaustive`).
    let Ok(true) = eval_c_pre_checked(&s.encrypt, &[m.clone(), k.clone()]) else {
        return false;
    };
    match eval_c_method_checked(&s.encrypt, &[m.clone(), k.clone()]) {
        Err(_) | Ok(CVal::Err) => false,
        Ok(c) => {
            if expr_has_shift(&s.encrypt.body) && !domain_holds_bool(&s.msg_domain, &c) {
                return false;
            }
            let Ok(true) = eval_c_pre_checked(&s.decrypt, &[c.clone(), k.clone()]) else {
                return false;
            };
            match eval_c_method_checked(&s.decrypt, &[c, k.clone()]) {
                Err(_) | Ok(CVal::Err) => false,
                Ok(out) => out == *m,
            }
        }
    }
}

pub fn correct_domains_within_exhaustive_budget(s: &CCScheme) -> bool {
    let (Some(sk), Some(sm)) = (
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.key_domain),
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.msg_domain),
    ) else {
        return false;
    };
    sk > 0 && sm > 0 && sk.saturating_mul(sm) <= CORRECT_MAX_EXHAUSTIVE
}

fn exhaustive_check(s: &CCScheme) -> bool {
    let (Some(sk), Some(sm)) = (
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.key_domain),
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.msg_domain),
    ) else {
        return false;
    };
    if sk == 0 || sm == 0 || sk.saturating_mul(sm) > CORRECT_MAX_EXHAUSTIVE {
        return false;
    }
    let (Some(ks), Some(ms)) = (finite_values(&s.key_domain), finite_values(&s.msg_domain))
    else {
        return false;
    };
    if ks.is_empty() || ms.is_empty() {
        return false;
    }
    ks.iter()
        .all(|k| ms.iter().all(|m| check_pair_exhaustive(s, k, m)))
}

fn is_pow2_exp(mut b: u64) -> Option<u32> {
    if b == 0 {
        return None;
    }
    let mut e = 0u32;
    while b > 1 {
        if b % 2 != 0 {
            return None;
        }
        b /= 2;
        e += 1;
    }
    Some(e)
}

fn same_pow2_domain(a: &CDomain, b: &CDomain) -> Option<CDomain> {
    match (a, b) {
        (CDomain::Nat(x), CDomain::Nat(y))
            if x == y && is_pow2_exp(*x).is_some() =>
        {
            Some(CDomain::Nat(*x))
        }
        (CDomain::AnyNat, CDomain::AnyNat) => Some(CDomain::AnyNat),
        _ => None,
    }
}

fn env_lookup<'a>(env: &'a [(String, CDomain)], name: &str) -> Option<&'a CDomain> {
    env.iter().find(|(n, _)| n == name).map(|(_, d)| d)
}

fn expr_domain(env: &[(String, CDomain)], expr: &CExpr) -> Option<CDomain> {
    match expr {
        CExpr::Var(n) => env_lookup(env, n).cloned(),
        CExpr::NatLit(_) => Some(CDomain::AnyNat),
        CExpr::BoolLit(_) => Some(CDomain::Bool),
        CExpr::Pair(a, b) => Some(CDomain::Pair(
            Box::new(expr_domain(env, a)?),
            Box::new(expr_domain(env, b)?),
        )),
        CExpr::Fst(a) => match expr_domain(env, a)? {
            CDomain::Pair(x, _) => Some(*x),
            _ => None,
        },
        CExpr::Snd(a) => match expr_domain(env, a)? {
            CDomain::Pair(_, y) => Some(*y),
            _ => None,
        },
        CExpr::ListNil => Some(CDomain::ListOf(Box::new(CDomain::AnyNat), Some(0))),
        CExpr::ListCons(h, t) => {
            let dh = expr_domain(env, h)?;
            let dt = expr_domain(env, t)?;
            if !domain_nat_only(&dh) {
                return None;
            }
            match dt {
                CDomain::ListOf(elem, Some(n)) if domain_nat_only(&elem) => {
                    Some(CDomain::ListOf(Box::new(CDomain::AnyNat), Some(n + 1)))
                }
                _ => None,
            }
        }
        CExpr::Len(e) => match expr_domain(env, e)? {
            CDomain::ListOf(_, _) => Some(CDomain::AnyNat),
            _ => None,
        },
        CExpr::Index(base, idx) => {
            let base_dom = expr_domain(env, base)?;
            match base_dom {
                CDomain::ListOf(elem, Some(len)) => match idx.as_ref() {
                    CExpr::NatLit(i) if *i < len => Some(*elem),
                    CExpr::Var(n) => match env_lookup(env, n)? {
                        CDomain::Nat(bound) if *bound <= len => Some(*elem),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            }
        }
        CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b) => {
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::AnyNat)
            } else {
                None
            }
        }
        CExpr::Mod(a, b) => {
            let da = expr_domain(env, a)?;
            let q = match b.as_ref() {
                CExpr::NatLit(q) if *q > 0 => *q,
                _ => return None,
            };
            if domain_nat_only(&da) {
                Some(CDomain::Nat(q))
            } else {
                None
            }
        }
        CExpr::ModAdd(a, b, q) | CExpr::ModSub(a, b, q) => {
            if *q == 0 {
                return None;
            }
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::Nat(*q))
            } else {
                None
            }
        }
        CExpr::Eq(a, b) => {
            let _ = (expr_domain(env, a)?, expr_domain(env, b)?);
            Some(CDomain::Bool)
        }
        CExpr::Lt(a, b) | CExpr::Le(a, b) => {
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::Bool)
            } else {
                None
            }
        }
        CExpr::Ite(c, t, f) => {
            if !matches!(expr_domain(env, c)?, CDomain::Bool) {
                return None;
            }
            let dt = expr_domain(env, t)?;
            let df = expr_domain(env, f)?;
            if dt == df {
                Some(dt)
            } else {
                None
            }
        }
        CExpr::LetIn { name, value, body } => {
            let dv = expr_domain(env, value)?;
            let mut env2 = env.to_vec();
            env2.insert(0, (name.clone(), dv));
            expr_domain(&env2, body)
        }
        _ => None,
    }
}

fn sbox_valid(table: &[u64], inv_table: &[u64]) -> bool {
    if table.len() != inv_table.len() {
        return false;
    }
    if table.len() > 65_536 || inv_table.iter().any(|&w| w >= 65_536) {
        return false;
    }
    let n = table.len() as u64;
    for (i, &v) in table.iter().enumerate() {
        if v >= n {
            return false;
        }
        if inv_table.get(v as usize).copied() != Some(i as u64) {
            return false;
        }
    }
    true
}

fn perm_valid(perm: &[u64], inv: &[u64]) -> bool {
    if perm.len() != inv.len() {
        return false;
    }
    let n = perm.len() as u64;
    if perm.iter().any(|&x| x >= n) || inv.iter().any(|&x| x >= n) {
        return false;
    }
    for i in 0..perm.len() {
        let j = inv[i] as usize;
        if perm.get(j).copied() != Some(i as u64) {
            return false;
        }
    }
    true
}

fn check_derived_rule(
    key_domain: &CDomain,
    extra_env: &[(String, CDomain)],
    dom: &CDomain,
    rule: &DerivedRule,
) -> Option<CDomain> {
    let mut env = vec![("k".to_string(), key_domain.clone())];
    env.extend_from_slice(extra_env);
    match rule {
        DerivedRule::XorScalar { other } => {
            if !domain_nat_only(dom) {
                return None;
            }
            let od = expr_domain(&env, other)?;
            if !domain_nat_only(&od) {
                return None;
            }
            same_pow2_domain(dom, &od)
        }
        DerivedRule::XorList { other } => match dom {
            CDomain::ListOf(elem, Some(len)) => {
                let od = expr_domain(&env, other)?;
                match od {
                    CDomain::ListOf(oe, Some(olen)) if olen == *len => {
                        let out = same_pow2_domain(elem, &oe)?;
                        Some(CDomain::ListOf(Box::new(out), Some(*len)))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        DerivedRule::AddMod { q, other, .. } | DerivedRule::SubMod { q, other, .. } => {
            if *q == 0 || !domain_nat_below(*q, dom) {
                return None;
            }
            let od = expr_domain(&env, other)?;
            if !domain_nat_only(&od) {
                return None;
            }
            Some(CDomain::Nat(*q))
        }
        DerivedRule::MapList { inner } => match dom {
            CDomain::ListOf(elem, len) => {
                let out = check_derived_rule(key_domain, extra_env, elem, inner)?;
                Some(CDomain::ListOf(Box::new(out), *len))
            }
            _ => None,
        },
        DerivedRule::RotList { amount, .. } => {
            let ad = expr_domain(&env, amount)?;
            if !domain_nat_only(&ad) {
                return None;
            }
            match dom {
                CDomain::ListOf(_, _) => Some(dom.clone()),
                _ => None,
            }
        }
        DerivedRule::ReverseList => match dom {
            CDomain::ListOf(_, _) => Some(dom.clone()),
            _ => None,
        },
        DerivedRule::Permute { perm, inv } => {
            if !perm_valid(perm, inv) {
                return None;
            }
            match dom {
                CDomain::ListOf(elem, Some(len)) if *len == perm.len() as u64 => {
                    Some(CDomain::ListOf(elem.clone(), Some(*len)))
                }
                _ => None,
            }
        }
        DerivedRule::Sbox { table, inv_table } => {
            if !sbox_valid(table, inv_table) {
                return None;
            }
            match dom {
                CDomain::Nat(b) if *b == table.len() as u64 => Some(CDomain::Nat(*b)),
                _ => None,
            }
        }
        DerivedRule::Feistel { f } => match dom {
            CDomain::Pair(a, b) if domain_nat_only(a) && domain_nat_only(b) => {
                let mut fenv = env.clone();
                fenv.push(("__x".to_string(), CDomain::AnyNat));
                let fd = expr_domain(&fenv, f)?;
                if !domain_nat_only(&fd) {
                    return None;
                }
                Some(CDomain::Pair(
                    Box::new(CDomain::AnyNat),
                    Box::new(CDomain::AnyNat),
                ))
            }
            _ => None,
        },
        DerivedRule::SwapPair => match dom {
            CDomain::Pair(a, b) => {
                let _ = (domain_nat_only(a), domain_nat_only(b));
                Some(CDomain::Pair(b.clone(), a.clone()))
            }
            _ => None,
        },
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => None,
    }
}

fn check_derived_rules(
    key_domain: &CDomain,
    rules_fwd: &[DerivedRule],
    mut dom: CDomain,
) -> Option<CDomain> {
    for r in rules_fwd {
        dom = check_derived_rule(key_domain, &[], &dom, r)?;
    }
    Some(dom)
}

fn var(name: &str) -> CExpr {
    CExpr::Var(name.to_string())
}
fn list_nats_expr(xs: &[u64]) -> CExpr {
    CExpr::NatList(xs.to_vec())
}
fn subst_expr_var(expr: &CExpr, name: &str, repl: &CExpr) -> CExpr {
    match expr {
        CExpr::Var(n) if n == name => repl.clone(),
        CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil
        | CExpr::NatList(_) | CExpr::Err => expr.clone(),
        CExpr::Pair(a, b) => CExpr::Pair(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Fst(a) => CExpr::Fst(Box::new(subst_expr_var(a, name, repl))),
        CExpr::Snd(a) => CExpr::Snd(Box::new(subst_expr_var(a, name, repl))),
        CExpr::ListCons(a, b) => CExpr::ListCons(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::MapList { var: v, list, body } => {
            let list2 = subst_expr_var(list, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::MapList {
                var: v.clone(),
                list: Box::new(list2),
                body: Box::new(body2),
            }
        }
        CExpr::MapRange { var: v, bound, body } => {
            let bound2 = subst_expr_var(bound, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::MapRange {
                var: v.clone(),
                bound: Box::new(bound2),
                body: Box::new(body2),
            }
        }
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => {
            let la = subst_expr_var(list_a, name, repl);
            let lb = subst_expr_var(list_b, name, repl);
            let body2 = if var_a == name || var_b == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::ZipMap {
                var_a: var_a.clone(),
                var_b: var_b.clone(),
                list_a: Box::new(la),
                list_b: Box::new(lb),
                body: Box::new(body2),
            }
        }
        CExpr::Len(a) => CExpr::Len(Box::new(subst_expr_var(a, name, repl))),
        CExpr::Index(a, b) => CExpr::Index(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Add(a, b) => CExpr::Add(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Sub(a, b) => CExpr::Sub(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Mul(a, b) => CExpr::Mul(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Mod(a, b) => CExpr::Mod(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Xor(a, b) => CExpr::Xor(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BitAnd(a, b) => CExpr::BitAnd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BitOr(a, b) => CExpr::BitOr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Shl(a, b) => CExpr::Shl(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Shr(a, b) => CExpr::Shr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Eq(a, b) => CExpr::Eq(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Lt(a, b) => CExpr::Lt(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Le(a, b) => CExpr::Le(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BNot(a) => CExpr::BNot(Box::new(subst_expr_var(a, name, repl))),
        CExpr::BAnd(a, b) => CExpr::BAnd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BOr(a, b) => CExpr::BOr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Ite(c, t, f) => CExpr::Ite(
            Box::new(subst_expr_var(c, name, repl)),
            Box::new(subst_expr_var(t, name, repl)),
            Box::new(subst_expr_var(f, name, repl)),
        ),
        CExpr::LetIn { name: v, value, body } => {
            let value2 = subst_expr_var(value, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::LetIn {
                name: v.clone(),
                value: Box::new(value2),
                body: Box::new(body2),
            }
        }
        CExpr::ModAdd(a, b, q) => CExpr::ModAdd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
            *q,
        ),
        CExpr::ModSub(a, b, q) => CExpr::ModSub(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
            *q,
        ),
        CExpr::RotList { left, list, amount } => CExpr::RotList {
            left: *left,
            list: Box::new(subst_expr_var(list, name, repl)),
            amount: Box::new(subst_expr_var(amount, name, repl)),
        },
        CExpr::ReverseList(a) => CExpr::ReverseList(Box::new(subst_expr_var(a, name, repl))),
    }
}

fn subst_rule_var(rule: &DerivedRule, name: &str, repl: &CExpr) -> DerivedRule {
    match rule {
        DerivedRule::XorScalar { other } => DerivedRule::XorScalar {
            other: subst_expr_var(other, name, repl),
        },
        DerivedRule::XorList { other } => DerivedRule::XorList {
            other: subst_expr_var(other, name, repl),
        },
        DerivedRule::AddMod { q, other, lhs_data } => DerivedRule::AddMod {
            q: *q,
            other: subst_expr_var(other, name, repl),
            lhs_data: *lhs_data,
        },
        DerivedRule::SubMod { q, other, lhs_data } => DerivedRule::SubMod {
            q: *q,
            other: subst_expr_var(other, name, repl),
            lhs_data: *lhs_data,
        },
        DerivedRule::MapList { inner } => DerivedRule::MapList {
            inner: Box::new(subst_rule_var(inner, name, repl)),
        },
        DerivedRule::RotList { left, amount } => DerivedRule::RotList {
            left: *left,
            amount: subst_expr_var(amount, name, repl),
        },
        DerivedRule::ReverseList => DerivedRule::ReverseList,
        DerivedRule::Permute { perm, inv } => DerivedRule::Permute {
            perm: perm.clone(),
            inv: inv.clone(),
        },
        DerivedRule::Sbox { table, inv_table } => DerivedRule::Sbox {
            table: table.clone(),
            inv_table: inv_table.clone(),
        },
        DerivedRule::Feistel { f } => DerivedRule::Feistel {
            f: subst_expr_var(f, name, repl),
        },
        DerivedRule::SwapPair => DerivedRule::SwapPair,
        DerivedRule::Loop { values, var, body } => DerivedRule::Loop {
            values: values.clone(),
            var: var.clone(),
            body: if var == name {
                body.clone()
            } else {
                body.iter()
                    .map(|r| subst_rule_var(r, name, repl))
                    .collect()
            },
        },
        DerivedRule::Unsupported => DerivedRule::Unsupported,
    }
}

fn flatten_rule(rule: &DerivedRule) -> Vec<DerivedRule> {
    match rule {
        DerivedRule::Loop { values, var, body } => {
            let mut out = Vec::new();
            for &v in values.iter().rev() {
                for br in body {
                    let inst = subst_rule_var(br, var, &CExpr::NatLit(v));
                    out.extend(flatten_rule(&inst));
                }
            }
            out
        }
        _ => vec![rule.clone()],
    }
}

pub fn flatten_derived_rules(rules: &[DerivedRule]) -> Vec<DerivedRule> {
    rules.iter().flat_map(flatten_rule).collect()
}

fn app_rule_fwd(rule: &DerivedRule, x: CExpr) -> CExpr {
    match rule {
        DerivedRule::XorScalar { other } => CExpr::Xor(Box::new(x), Box::new(other.clone())),
        DerivedRule::XorList { other } => CExpr::ZipMap {
            var_a: "x".to_string(),
            var_b: "y".to_string(),
            list_a: Box::new(x),
            list_b: Box::new(other.clone()),
            body: Box::new(CExpr::Xor(Box::new(var("x")), Box::new(var("y")))),
        },
        DerivedRule::AddMod { q, other, .. } => CExpr::ModAdd(
            Box::new(other.clone()),
            Box::new(x),
            *q,
        ),
        DerivedRule::SubMod { q, other, lhs_data } => {
            if *lhs_data {
                CExpr::ModSub(Box::new(x), Box::new(other.clone()), *q)
            } else {
                CExpr::ModSub(Box::new(other.clone()), Box::new(x), *q)
            }
        }
        DerivedRule::MapList { inner } => CExpr::MapList {
            var: "x".to_string(),
            list: Box::new(x),
            body: Box::new(app_rule_fwd(inner, var("x"))),
        },
        DerivedRule::RotList { left, amount } => CExpr::RotList {
            left: *left,
            list: Box::new(x),
            amount: Box::new(amount.clone()),
        },
        DerivedRule::ReverseList => CExpr::ReverseList(Box::new(x)),
        DerivedRule::Permute { perm, .. } => CExpr::LetIn {
            name: "__s".to_string(),
            value: Box::new(x),
            body: Box::new(CExpr::MapRange {
                var: "__i".to_string(),
                bound: Box::new(CExpr::Len(Box::new(var("__s")))),
                body: Box::new(CExpr::Index(
                    Box::new(var("__s")),
                    Box::new(CExpr::Index(
                        Box::new(list_nats_expr(perm)),
                        Box::new(var("__i")),
                    )),
                )),
            }),
        },
        DerivedRule::Sbox { table, .. } => CExpr::Index(
            Box::new(list_nats_expr(table)),
            Box::new(x),
        ),
        DerivedRule::Feistel { f } => CExpr::Pair(
            Box::new(CExpr::Snd(Box::new(x.clone()))),
            Box::new(CExpr::Xor(
                Box::new(CExpr::Fst(Box::new(x.clone()))),
                Box::new(CExpr::LetIn {
                    name: "__x".to_string(),
                    value: Box::new(CExpr::Snd(Box::new(x))),
                    body: Box::new(f.clone()),
                }),
            )),
        ),
        DerivedRule::SwapPair => CExpr::Pair(
            Box::new(CExpr::Snd(Box::new(x.clone()))),
            Box::new(CExpr::Fst(Box::new(x))),
        ),
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => CExpr::Err,
    }
}

fn app_rule_inv(rule: &DerivedRule, x: CExpr) -> CExpr {
    match rule {
        DerivedRule::XorScalar { .. } | DerivedRule::XorList { .. } => {
            app_rule_fwd(rule, x)
        }
        DerivedRule::AddMod { q, other, .. } => {
            CExpr::ModSub(Box::new(x), Box::new(other.clone()), *q)
        }
        DerivedRule::SubMod { q, other, lhs_data } => {
            if *lhs_data {
                CExpr::ModAdd(Box::new(x), Box::new(other.clone()), *q)
            } else {
                CExpr::ModSub(Box::new(other.clone()), Box::new(x), *q)
            }
        }
        DerivedRule::MapList { inner } => CExpr::MapList {
            var: "x".to_string(),
            list: Box::new(x),
            body: Box::new(app_rule_inv(inner, var("x"))),
        },
        DerivedRule::RotList { left, amount } => CExpr::RotList {
            left: !*left,
            list: Box::new(x),
            amount: Box::new(amount.clone()),
        },
        DerivedRule::ReverseList => CExpr::ReverseList(Box::new(x)),
        DerivedRule::Permute { inv, .. } => CExpr::LetIn {
            name: "__s".to_string(),
            value: Box::new(x),
            body: Box::new(CExpr::MapRange {
                var: "__i".to_string(),
                bound: Box::new(CExpr::Len(Box::new(var("__s")))),
                body: Box::new(CExpr::Index(
                    Box::new(var("__s")),
                    Box::new(CExpr::Index(
                        Box::new(list_nats_expr(inv)),
                        Box::new(var("__i")),
                    )),
                )),
            }),
        },
        DerivedRule::Sbox { inv_table, .. } => CExpr::Index(
            Box::new(list_nats_expr(inv_table)),
            Box::new(x),
        ),
        DerivedRule::Feistel { f } => CExpr::Pair(
            Box::new(CExpr::Xor(
                Box::new(CExpr::Snd(Box::new(x.clone()))),
                Box::new(CExpr::LetIn {
                    name: "__x".to_string(),
                    value: Box::new(CExpr::Fst(Box::new(x.clone()))),
                    body: Box::new(f.clone()),
                }),
            )),
            Box::new(CExpr::Fst(Box::new(x))),
        ),
        DerivedRule::SwapPair => app_rule_fwd(rule, x),
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => CExpr::Err,
    }
}


pub fn normalize_c_expr(e: &CExpr) -> CExpr {
    fn n(e: &CExpr) -> CExpr {
        match e {
            CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil
            | CExpr::NatList(_) | CExpr::Err => e.clone(),
            CExpr::Pair(a, b) => CExpr::Pair(Box::new(n(a)), Box::new(n(b))),
            CExpr::Fst(a) => {
                let na = n(a);
                match na {
                    CExpr::Pair(x, _) => *x,
                    other => CExpr::Fst(Box::new(other)),
                }
            }
            CExpr::Snd(a) => {
                let na = n(a);
                match na {
                    CExpr::Pair(_, y) => *y,
                    other => CExpr::Snd(Box::new(other)),
                }
            }
            CExpr::ListCons(a, b) => CExpr::ListCons(Box::new(n(a)), Box::new(n(b))),
            CExpr::MapList { var, list, body } => CExpr::MapList {
                var: var.clone(),
                list: Box::new(n(list)),
                body: Box::new(n(body)),
            },
            CExpr::MapRange { var, bound, body } => CExpr::MapRange {
                var: var.clone(),
                bound: Box::new(n(bound)),
                body: Box::new(n(body)),
            },
            CExpr::ZipMap { var_a, var_b, list_a, list_b, body } => CExpr::ZipMap {
                var_a: var_a.clone(),
                var_b: var_b.clone(),
                list_a: Box::new(n(list_a)),
                list_b: Box::new(n(list_b)),
                body: Box::new(n(body)),
            },
            CExpr::Len(a) => CExpr::Len(Box::new(n(a))),
            CExpr::Index(a, b) => CExpr::Index(Box::new(n(a)), Box::new(n(b))),
            CExpr::Add(a, b) => CExpr::Add(Box::new(n(a)), Box::new(n(b))),
            CExpr::Sub(a, b) => CExpr::Sub(Box::new(n(a)), Box::new(n(b))),
            CExpr::Mul(a, b) => CExpr::Mul(Box::new(n(a)), Box::new(n(b))),
            CExpr::Mod(a, b) => CExpr::Mod(Box::new(n(a)), Box::new(n(b))),
            CExpr::Xor(a, b) => CExpr::Xor(Box::new(n(a)), Box::new(n(b))),
            CExpr::BitAnd(a, b) => CExpr::BitAnd(Box::new(n(a)), Box::new(n(b))),
            CExpr::BitOr(a, b) => CExpr::BitOr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Shl(a, b) => CExpr::Shl(Box::new(n(a)), Box::new(n(b))),
            CExpr::Shr(a, b) => CExpr::Shr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Eq(a, b) => CExpr::Eq(Box::new(n(a)), Box::new(n(b))),
            CExpr::Lt(a, b) => CExpr::Lt(Box::new(n(a)), Box::new(n(b))),
            CExpr::Le(a, b) => CExpr::Le(Box::new(n(a)), Box::new(n(b))),
            CExpr::BNot(a) => CExpr::BNot(Box::new(n(a))),
            CExpr::BAnd(a, b) => CExpr::BAnd(Box::new(n(a)), Box::new(n(b))),
            CExpr::BOr(a, b) => CExpr::BOr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Ite(c, t, f) => CExpr::Ite(Box::new(n(c)), Box::new(n(t)), Box::new(n(f))),
            CExpr::LetIn { name, value, body } => CExpr::LetIn {
                name: name.clone(),
                value: Box::new(n(value)),
                body: Box::new(n(body)),
            },
            CExpr::ModAdd(a, b, q) => CExpr::ModAdd(Box::new(n(a)), Box::new(n(b)), *q),
            CExpr::ModSub(a, b, q) => CExpr::ModSub(Box::new(n(a)), Box::new(n(b)), *q),
            CExpr::RotList { left, list, amount } => CExpr::RotList {
                left: *left,
                list: Box::new(n(list)),
                amount: Box::new(n(amount)),
            },
            CExpr::ReverseList(a) => CExpr::ReverseList(Box::new(n(a))),
        }
    }
    n(e)
}

pub fn compose_derived_fwd(rules: &[DerivedRule], input: CExpr) -> CExpr {
    rules
        .iter()
        .rev()
        .fold(input, |acc, r| app_rule_fwd(r, acc))
}

pub fn compose_derived_inv(rules: &[DerivedRule], input: CExpr) -> CExpr {
    rules.iter().fold(input, |acc, r| app_rule_inv(r, acc))
}

pub fn check_derived_rules_for_scheme(
    key_domain: &CDomain,
    msg_domain: &CDomain,
    rules_inv_order: &[DerivedRule],
) -> bool {
    let mut fwd: Vec<DerivedRule> = rules_inv_order.to_vec();
    fwd.reverse();
    check_derived_rules(key_domain, &fwd, msg_domain.clone()).is_some()
}

/// Strictly rejects empty domains (`Nat(0)`, or pairs/lists of empty domains)
/// across ALL proof modes (`Exhaustive`, `Algebraic`, `Derived`), matching `CoreV3Correct.lean` (`RT-W1-6`).
fn domain_non_empty(d: &CDomain) -> bool {
    match d {
        CDomain::Nat(0) => false,
        CDomain::Nat(_) | CDomain::Bool | CDomain::AnyNat => true,
        CDomain::Pair(a, b) => domain_non_empty(a) && domain_non_empty(b),
        CDomain::ListOf(elem, Some(0)) => domain_non_empty(elem),
        CDomain::ListOf(elem, Some(n)) => *n <= MAX_CORRECT_LIST_LEN && domain_non_empty(elem),
        CDomain::ListOf(elem, None) => domain_non_empty(elem),
    }
}

pub fn check_correct_proof(s: &CCScheme, proof: &CorrectProof) -> bool {
    if !domain_non_empty(&s.key_domain) || !domain_non_empty(&s.msg_domain) {
        return false;
    }
    match proof {
        CorrectProof::Exhaustive => kind_ok(s) && exhaustive_check(s),
        CorrectProof::XorScalar => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && domain_nat_only(&s.msg_domain)
                && body_xor(&s.encrypt.body, &CExpr::Var("m".into()), &CExpr::Var("k".into()))
                && body_xor(&s.decrypt.body, &CExpr::Var("c".into()), &CExpr::Var("k".into()))
        }
        CorrectProof::XorListScalarKey => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && msg_list_nat(s)
                && body_map_list_xor(
                    &s.encrypt.body,
                    &CExpr::Var("m".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("k".into()),
                )
                && body_map_list_xor(
                    &s.decrypt.body,
                    &CExpr::Var("c".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("k".into()),
                )
        }
        CorrectProof::XorZipKey => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && key_list_nat_and_msg_list_nat_same_len(s)
                && body_zip_map_xor(
                    &s.encrypt.body,
                    &CExpr::Var("m".into()),
                    &CExpr::Var("k".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("y".into()),
                )
                && body_zip_map_xor(
                    &s.decrypt.body,
                    &CExpr::Var("c".into()),
                    &CExpr::Var("k".into()),
                    &CExpr::Var("x".into()),
                    &CExpr::Var("y".into()),
                )
        }
        CorrectProof::AddModScalar(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && domain_nat_below(*q, &s.msg_domain)
                && s.encrypt.body
                    == CExpr::ModAdd(
                        Box::new(CExpr::Var("k".into())),
                        Box::new(CExpr::Var("m".into())),
                        *q,
                    )
                && s.decrypt.body
                    == CExpr::ModSub(
                        Box::new(CExpr::Var("c".into())),
                        Box::new(CExpr::Var("k".into())),
                        *q,
                    )
        }
        CorrectProof::AddModListScalarKey(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && domain_nat_only(&s.key_domain)
                && msg_list_below(*q, s)
                && s.encrypt.body
                    == CExpr::MapList {
                        var: "x".into(),
                        list: Box::new(CExpr::Var("m".into())),
                        body: Box::new(CExpr::ModAdd(
                            Box::new(CExpr::Var("k".into())),
                            Box::new(CExpr::Var("x".into())),
                            *q,
                        )),
                    }
                && s.decrypt.body
                    == CExpr::MapList {
                        var: "x".into(),
                        list: Box::new(CExpr::Var("c".into())),
                        body: Box::new(CExpr::ModSub(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("k".into())),
                            *q,
                        )),
                    }
        }
        CorrectProof::AddModZipKey(q) => {
            kind_ok(s)
                && *q > 0
                && params_ok(s)
                && no_pre(s)
                && key_list_nat_and_msg_list_below_same_len(*q, s)
                && s.encrypt.body
                    == CExpr::ZipMap {
                        var_a: "x".into(),
                        var_b: "y".into(),
                        list_a: Box::new(CExpr::Var("m".into())),
                        list_b: Box::new(CExpr::Var("k".into())),
                        body: Box::new(CExpr::ModAdd(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("y".into())),
                            *q,
                        )),
                    }
                && s.decrypt.body
                    == CExpr::ZipMap {
                        var_a: "x".into(),
                        var_b: "y".into(),
                        list_a: Box::new(CExpr::Var("c".into())),
                        list_b: Box::new(CExpr::Var("k".into())),
                        body: Box::new(CExpr::ModSub(
                            Box::new(CExpr::Var("x".into())),
                            Box::new(CExpr::Var("y".into())),
                            *q,
                        )),
                    }
        }
        CorrectProof::Derived { rules } => {
            kind_ok(s)
                && params_ok(s)
                && no_pre(s)
                && check_derived_rules_for_scheme(&s.key_domain, &s.msg_domain, rules)
                && normalize_c_expr(&s.encrypt.body)
                    == normalize_c_expr(&compose_derived_fwd(rules, CExpr::Var("m".into())))
                && normalize_c_expr(&s.decrypt.body)
                    == normalize_c_expr(&compose_derived_inv(rules, CExpr::Var("c".into())))
        }
    }
}

// ============================================================================
// 4. Limits, Certificate Checker, Strict JSON Parser
// ============================================================================

fn validate_expr(expr: &CExpr, depth: usize, nodes: &mut usize) -> Result<(), String> {
    if depth > MAX_CORRECT_EXPR_DEPTH {
        return Err(format!(
            "expression depth {} exceeds limit {}",
            depth, MAX_CORRECT_EXPR_DEPTH
        ));
    }
    *nodes += 1;
    if *nodes > MAX_CORRECT_EXPR_NODES {
        return Err(format!(
            "expression node count exceeds limit {}",
            MAX_CORRECT_EXPR_NODES
        ));
    }
    match expr {
        CExpr::Var(_)
        | CExpr::NatLit(_)
        | CExpr::BoolLit(_)
        | CExpr::ListNil
        | CExpr::NatList(_)
        | CExpr::Err => {}
        CExpr::Fst(a)
        | CExpr::Snd(a)
        | CExpr::Len(a)
        | CExpr::BNot(a)
        | CExpr::ReverseList(a) => validate_expr(a, depth + 1, nodes)?,
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => {
            validate_expr(a, depth + 1, nodes)?;
            validate_expr(b, depth + 1, nodes)?;
        }
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            validate_expr(list, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
        CExpr::ZipMap {
            list_a,
            list_b,
            body,
            ..
        } => {
            validate_expr(list_a, depth + 1, nodes)?;
            validate_expr(list_b, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
        CExpr::RotList { list, amount, .. } => {
            validate_expr(list, depth + 1, nodes)?;
            validate_expr(amount, depth + 1, nodes)?;
        }
        CExpr::Ite(c, t, f) => {
            validate_expr(c, depth + 1, nodes)?;
            validate_expr(t, depth + 1, nodes)?;
            validate_expr(f, depth + 1, nodes)?;
        }
        CExpr::LetIn { value, body, .. } => {
            validate_expr(value, depth + 1, nodes)?;
            validate_expr(body, depth + 1, nodes)?;
        }
    }
    Ok(())
}

fn validate_core_limits(s: &CCScheme) -> Result<(), String> {
    let mut nodes = 0usize;
    validate_expr(&s.encrypt.body, 1, &mut nodes)?;
    if let Some(pre) = &s.encrypt.precondition {
        validate_expr(pre, 1, &mut nodes)?;
    }
    validate_expr(&s.decrypt.body, 1, &mut nodes)?;
    if let Some(pre) = &s.decrypt.precondition {
        validate_expr(pre, 1, &mut nodes)?;
    }
    Ok(())
}

pub fn check_correct_cert_v3(cert: &ProofCertificateV3Correct) -> CertCheckResultV3Correct {
    let computed = compute_correct_cert_v3_blake3(cert);
    let thm = cert.theorem_name.clone();
    let pk = cert.proof.kind_label();
    let reject = |code: &str| CertCheckResultV3Correct::reject(computed.clone(), thm.clone(), pk, code);
    if cert.schema_version != CORE_V3_CORRECT_SCHEMA_VERSION {
        return reject(&format!(
            "invalid schema_version: expected {}, found {}",
            CORE_V3_CORRECT_SCHEMA_VERSION, cert.schema_version
        ));
    }
    if cert.kind != CORE_V3_CORRECT_KIND {
        return reject(&format!(
            "invalid kind: expected `{}`, found `{}`",
            CORE_V3_CORRECT_KIND, cert.kind
        ));
    }
    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("scheme_kind", cert.scheme_kind.as_str()),
    ] {
        if val.trim().is_empty() {
            return reject(&format!("certificate field `{field}` must be non-empty"));
        }
    }
    if cert.core.scheme_name != cert.scheme_name {
        return reject(&format!(
            "core.scheme_name `{}` does not match certificate scheme_name `{}`",
            cert.core.scheme_name, cert.scheme_name
        ));
    }
    if !cert.core.kind.matches_label(&cert.scheme_kind) {
        return reject(&format!(
            "certificate scheme_kind `{}` does not match core.kind `{:?}`",
            cert.scheme_kind, cert.core.kind
        ));
    }
    if !cert.theorem_name.ends_with("_correct") {
        return reject("theorem_name must end with `_correct` (the <Scheme>_correct obligation)");
    }
    if !is_valid_blake3_hex(&cert.core_blake3) || cert.core_blake3 != computed {
        return reject(&format!(
            "core_blake3 mismatch: claimed `{}`, computed `{}`",
            cert.core_blake3, computed
        ));
    }
    if let Err(e) = validate_core_limits(&cert.core) {
        return reject(&e);
    }
    if let CorrectProof::Derived { rules } = &cert.proof {
        let mut nodes = 0usize;
        fn validate_rule(rule: &DerivedRule, depth: usize, nodes: &mut usize) -> Result<(), String> {
            if depth > MAX_CORRECT_EXPR_DEPTH {
                return Err(format!("derived rule depth exceeds {}", MAX_CORRECT_EXPR_DEPTH));
            }
            *nodes += 1;
            if *nodes > MAX_CORRECT_EXPR_NODES {
                return Err(format!("derived rule node count exceeds {}", MAX_CORRECT_EXPR_NODES));
            }
            match rule {
                DerivedRule::XorScalar { other }
                | DerivedRule::XorList { other }
                | DerivedRule::AddMod { other, .. }
                | DerivedRule::SubMod { other, .. } => validate_expr(other, depth + 1, nodes)?,
                DerivedRule::MapList { inner } => validate_rule(inner, depth + 1, nodes)?,
                DerivedRule::RotList { amount, .. } => validate_expr(amount, depth + 1, nodes)?,
                DerivedRule::Feistel { f } => validate_expr(f, depth + 1, nodes)?,
                DerivedRule::Loop { body, .. } => {
                    for b in body {
                        validate_rule(b, depth + 1, nodes)?;
                    }
                }
                DerivedRule::ReverseList
                | DerivedRule::Permute { .. }
                | DerivedRule::Sbox { .. }
                | DerivedRule::SwapPair
                | DerivedRule::Unsupported => {}
            }
            Ok(())
        }
        for r in rules {
            if let Err(e) = validate_rule(r, 1, &mut nodes) {
                return reject(&e);
            }
        }
    }
    if !check_correct_proof(&cert.core, &cert.proof) {
        return reject(&format!(
            "correctness obligation `{}` for scheme `{}` is not discharged by proof `{}`: decrypt(encrypt(m)) != m for some key/message (or proof shape/domain check failed)",
            cert.theorem_name, cert.scheme_name, pk
        ));
    }
    CertCheckResultV3Correct::accept(computed, thm, pk)
}

pub fn check_correct_cert_v3_json(json: &str) -> CertCheckResultV3Correct {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();
    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3Correct::reject(
            raw_digest,
            String::new(),
            "",
            format!("strict JSON prescan rejected payload: {reason}"),
        );
    }
    match serde_json::from_str::<ProofCertificateV3Correct>(json) {
        Ok(cert) => check_correct_cert_v3(&cert),
        Err(err) => CertCheckResultV3Correct::reject(
            raw_digest,
            String::new(),
            "",
            format!("malformed ProofCertificateV3Correct JSON: {err}"),
        ),
    }
}

// ============================================================================
// 5. Lean 4 Module Emitter
// ============================================================================

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    let trimmed = out.trim_matches('_').to_string();
    let mut s = if trimmed.is_empty() {
        "scheme".to_string()
    } else {
        trimmed
    };
    if s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s.insert(0, 'm');
    }
    match s.as_str() {
        "def" | "theorem" | "lemma" | "example" | "inductive" | "structure" | "where" | "match"
        | "with" | "fun" | "let" | "if" | "then" | "else" | "import" | "namespace" | "end"
        | "section" | "in" | "do" | "by" | "class" | "instance" | "open" | "export" | "private"
        | "protected" | "noncomputable" | "abbrev" | "axiom" | "constant" | "variable"
        | "universe" | "have" | "show" | "calc" | "forall" | "exists" | "true" | "false"
        | "Type" | "Prop" | "Sort" | "return" | "for" | "while" | "mut" | "try" | "catch"
        | "finally" | "throw" | "sorry" | "admit" | "partial" | "unsafe" | "mutual"
        | "deriving" | "extends" => format!("po_{s}"),
        _ => s,
    }
}

fn emit_lean_domain(d: &CDomain) -> String {
    match d {
        CDomain::Nat(b) => format!("(.nat {b})"),
        CDomain::Bool => ".bool".to_string(),
        CDomain::Pair(a, b) => format!("(.pair {} {})", emit_lean_domain(a), emit_lean_domain(b)),
        CDomain::ListOf(elem, Some(n)) => {
            format!("(.listOf {} (some {n}))", emit_lean_domain(elem))
        }
        CDomain::ListOf(elem, None) => format!("(.listOf {} none)", emit_lean_domain(elem)),
        CDomain::AnyNat => ".anyNat".to_string(),
    }
}

fn emit_lean_expr(e: &CExpr) -> String {
    match e {
        CExpr::Var(s) => format!("(.var {})", lean_quote(s)),
        CExpr::NatLit(n) => format!("(.natLit {n})"),
        CExpr::BoolLit(b) => format!("(.boolLit {b})"),
        CExpr::Pair(a, b) => format!("(.pair {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Fst(a) => format!("(.fst {})", emit_lean_expr(a)),
        CExpr::Snd(a) => format!("(.snd {})", emit_lean_expr(a)),
        CExpr::ListNil => ".listNil".to_string(),
        CExpr::ListCons(a, b) => {
            format!("(.listCons {} {})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::MapList { var, list, body } => format!(
            "(.mapList {} {} {})",
            lean_quote(var),
            emit_lean_expr(list),
            emit_lean_expr(body)
        ),
        CExpr::MapRange { var, bound, body } => format!(
            "(.mapRange {} {} {})",
            lean_quote(var),
            emit_lean_expr(bound),
            emit_lean_expr(body)
        ),
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => format!(
            "(.zipMap {} {} {} {} {})",
            lean_quote(var_a),
            lean_quote(var_b),
            emit_lean_expr(list_a),
            emit_lean_expr(list_b),
            emit_lean_expr(body)
        ),
        CExpr::Len(a) => format!("(.len {})", emit_lean_expr(a)),
        CExpr::Index(a, b) => format!("(.index {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Add(a, b) => format!("(.add {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Sub(a, b) => format!("(.sub {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Mul(a, b) => format!("(.mul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Mod(a, b) => format!("(.mod {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Xor(a, b) => format!("(.xor {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BitAnd(a, b) => format!("(.bitAnd {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BitOr(a, b) => format!("(.bitOr {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Shl(a, b) => format!("(.shl {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Shr(a, b) => format!("(.shr {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Eq(a, b) => format!("(.eq {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Lt(a, b) => format!("(.lt {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Le(a, b) => format!("(.le {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BNot(a) => format!("(.bnot {})", emit_lean_expr(a)),
        CExpr::BAnd(a, b) => format!("(.band {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::BOr(a, b) => format!("(.bor {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_expr(c),
            emit_lean_expr(t),
            emit_lean_expr(f)
        ),
        CExpr::LetIn { name, value, body } => format!(
            "(.letIn {} {} {})",
            lean_quote(name),
            emit_lean_expr(value),
            emit_lean_expr(body)
        ),
        CExpr::ModAdd(a, b, q) => {
            format!("(.modAdd {} {} {q})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::ModSub(a, b, q) => {
            format!("(.modSub {} {} {q})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CExpr::RotList { left, list, amount } => format!(
            "(.rotList {} {} {})",
            if *left { "true" } else { "false" },
            emit_lean_expr(list),
            emit_lean_expr(amount)
        ),
        CExpr::ReverseList(a) => format!("(.reverseList {})", emit_lean_expr(a)),
        CExpr::NatList(xs) => format!(
            "(.natList [{}])",
            xs.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")
        ),
        CExpr::Err => ".err".to_string(),
    }
}

fn emit_lean_method(m: &CCMethod) -> String {
    let params: Vec<String> = m.params.iter().map(|p| lean_quote(p)).collect();
    let pre = match &m.precondition {
        None => "none".to_string(),
        Some(e) => format!("(some {})", emit_lean_expr(e)),
    };
    format!(
        "{{ params := [{}], body := {}, precondition := {} }}",
        params.join(", "),
        emit_lean_expr(&m.body),
        pre
    )
}

fn emit_lean_proof(p: &CorrectProof) -> String {
    match p {
        CorrectProof::Exhaustive => ".exhaustive".to_string(),
        CorrectProof::XorScalar => ".xorScalar".to_string(),
        CorrectProof::XorListScalarKey => ".xorListScalarKey".to_string(),
        CorrectProof::XorZipKey => ".xorZipKey".to_string(),
        CorrectProof::AddModScalar(q) => format!("(.addModScalar {q})"),
        CorrectProof::AddModListScalarKey(q) => format!("(.addModListScalarKey {q})"),
        CorrectProof::AddModZipKey(q) => format!("(.addModZipKey {q})"),
        CorrectProof::Derived { rules } => {
            let parts: Vec<String> = rules.iter().map(emit_lean_derived_rule).collect();
            format!("(.derived [{}])", parts.join(", "))
        }
    }
}

fn emit_lean_rule_list(items: &[u64]) -> String {
    format!(
        "[{}]",
        items.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(", ")
    )
}

fn emit_lean_derived_rule(r: &DerivedRule) -> String {
    match r {
        DerivedRule::XorScalar { other } => format!("(.xorScalar {})", emit_lean_expr(other)),
        DerivedRule::XorList { other } => format!("(.xorList {})", emit_lean_expr(other)),
        DerivedRule::AddMod { q, other, lhs_data } => format!(
            "(.addMod {q} {} {})",
            emit_lean_expr(other),
            if *lhs_data { "true" } else { "false" }
        ),
        DerivedRule::SubMod { q, other, lhs_data } => format!(
            "(.subMod {q} {} {})",
            emit_lean_expr(other),
            if *lhs_data { "true" } else { "false" }
        ),
        DerivedRule::MapList { inner } => {
            format!("(.mapList {})", emit_lean_derived_rule(inner))
        }
        DerivedRule::RotList { left, amount } => format!(
            "(.rotList {} {})",
            if *left { "true" } else { "false" },
            emit_lean_expr(amount)
        ),
        DerivedRule::ReverseList => "(.reverseList)".to_string(),
        DerivedRule::Permute { perm, inv } => format!(
            "(.permute {} {})",
            emit_lean_rule_list(perm),
            emit_lean_rule_list(inv)
        ),
        DerivedRule::Sbox { table, inv_table } => format!(
            "(.sbox {} {})",
            emit_lean_rule_list(table),
            emit_lean_rule_list(inv_table)
        ),
        DerivedRule::Feistel { f } => format!("(.feistel {})", emit_lean_expr(f)),
        DerivedRule::SwapPair => "(.swapPair)".to_string(),
        DerivedRule::Loop { values, var, body } => format!(
            "(.loop {} {} [{}])",
            emit_lean_rule_list(values),
            lean_quote(var),
            body.iter().map(emit_lean_derived_rule).collect::<Vec<_>>().join(", ")
        ),
        DerivedRule::Unsupported => "(.unsupported)".to_string(),
    }
}

pub fn emit_lean_v3_correct_module(cert: &ProofCertificateV3Correct) -> String {
    let thm_id = sanitize_lean_ident(&cert.theorem_name);
    let core_id = format!("{thm_id}_core");
    let proof_id = format!("{thm_id}_proof");
    let mut out = String::new();
    let theorem_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.scheme_name);
    let core_blake3 = crate::core_v3::sanitize_lean_block_comment_field(&cert.core_blake3);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_correct::emit_lean_v3_correct_module\n");
    out.push_str(&format!("  Obligation: {} (scheme `{}`)\n", theorem_name, scheme_name));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str(&format!("  Proof method: {}\n", cert.proof.kind_label()));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str("set_option maxRecDepth 100000\n\n");
    out.push_str(&format!("def {core_id} : CCScheme := {{\n"));
    out.push_str(&format!("  schemeName := {},\n", lean_quote(&cert.core.scheme_name)));
    out.push_str(&format!("  kind := {},\n", cert.core.kind.as_lean()));
    out.push_str(&format!("  keyDomain := {},\n", emit_lean_domain(&cert.core.key_domain)));
    out.push_str(&format!("  msgDomain := {},\n", emit_lean_domain(&cert.core.msg_domain)));
    out.push_str(&format!("  encrypt := {},\n", emit_lean_method(&cert.core.encrypt)));
    out.push_str(&format!("  decrypt := {}\n", emit_lean_method(&cert.core.decrypt)));
    out.push_str("}\n\n");
    let cert_id = format!("{thm_id}_cert");
    out.push_str(&format!("def {proof_id} : CorrectProof := {}\n\n", emit_lean_proof(&cert.proof)));
    out.push_str(&format!("def {cert_id} : CorrectCertV3 := {{\n"));
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!("  kind := {},\n", lean_quote(&cert.kind)));
    out.push_str(&format!("  theoremName := {},\n", lean_quote(&cert.theorem_name)));
    out.push_str(&format!("  schemeName := {},\n", lean_quote(&cert.scheme_name)));
    out.push_str(&format!("  schemeKind := {},\n", lean_quote(&cert.scheme_kind)));
    out.push_str(&format!("  core := {core_id},\n"));
    out.push_str(&format!("  proof := {proof_id},\n"));
    out.push_str(&format!("  coreDigest := {}\n", lean_quote(&cert.core_blake3)));
    out.push_str("}\n\n");
    out.push_str(&format!(
        "theorem {cert_id}_valid : checkCorrectCertV3 {cert_id} = true := by decide\n\n"
    ));
    out.push_str(&format!(
        "theorem {thm_id} : CorrectObligation {core_id} := by\n  apply checkProof_sound {core_id} {proof_id}\n  have h := {cert_id}_valid\n  simp only [checkCorrectCertV3, Bool.and_eq_true] at h\n  exact h.2\n\n"
    ));
    out.push_str(&format!("#print axioms {thm_id}\n"));
    out
}
