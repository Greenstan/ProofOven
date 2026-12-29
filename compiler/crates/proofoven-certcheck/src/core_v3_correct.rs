//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness certificates for
//! hand-written `decrypt` methods.
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3Correct.lean` 1-to-1:
//! deep-embedded core expression AST, exact interpreter, finite-domain checker,
//! algebraic shape checker, strict JSON verifier, BLAKE3 digest, and Lean emitter.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const CORE_V3_CORRECT_SCHEMA_VERSION: u32 = 3;
pub const CORE_V3_CORRECT_KIND: &str = "correctness";
pub const CORRECT_MAX_EXHAUSTIVE: u128 = 100_000;
pub const MAX_CORRECT_EXPR_DEPTH: usize = 512;
pub const MAX_CORRECT_EXPR_NODES: usize = 250_000;

// ============================================================================
// 1. Core AST (1-to-1 mirror of CoreV3Correct.lean)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CVal {
    Nat(u128),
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
    Err,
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
pub fn eval_c_expr(env: &Env, expr: &CExpr) -> CVal {
    match expr {
        CExpr::Var(name) => env_get(env, name),
        CExpr::NatLit(n) => CVal::Nat(*n as u128),
        CExpr::BoolLit(b) => CVal::Bool(*b),
        CExpr::Pair(a, b) => CVal::Pair(
            Box::new(eval_c_expr(env, a)),
            Box::new(eval_c_expr(env, b)),
        ),
        CExpr::Fst(e) => match eval_c_expr(env, e) {
            CVal::Pair(x, _) => *x,
            _ => CVal::Err,
        },
        CExpr::Snd(e) => match eval_c_expr(env, e) {
            CVal::Pair(_, y) => *y,
            _ => CVal::Err,
        },
        CExpr::ListNil => CVal::List(Vec::new()),
        CExpr::ListCons(h, t) => {
            let hv = eval_c_expr(env, h);
            match eval_c_expr(env, t) {
                CVal::List(mut xs) => {
                    xs.insert(0, hv);
                    CVal::List(xs)
                }
                _ => CVal::Err,
            }
        }
        CExpr::MapList { var, list, body } => match eval_c_expr(env, list) {
            CVal::List(xs) => CVal::List(
                xs.into_iter()
                    .map(|x| eval_c_expr(&env_set(env.clone(), var, x), body))
                    .collect(),
            ),
            _ => CVal::Err,
        },
        CExpr::MapRange { var, bound, body } => match eval_c_expr(env, bound) {
            CVal::Nat(n) => CVal::List(
                (0..n)
                    .map(|i| eval_c_expr(&env_set(env.clone(), var, CVal::Nat(i)), body))
                    .collect(),
            ),
            _ => CVal::Err,
        },
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => match (eval_c_expr(env, list_a), eval_c_expr(env, list_b)) {
            (CVal::List(xs), CVal::List(ys)) => CVal::List(
                xs.into_iter()
                    .zip(ys.into_iter())
                    .map(|(a, b)| {
                        let e1 = env_set(env.clone(), var_a, a);
                        let e2 = env_set(e1, var_b, b);
                        eval_c_expr(&e2, body)
                    })
                    .collect(),
            ),
            _ => CVal::Err,
        },
        CExpr::Len(e) => match eval_c_expr(env, e) {
            CVal::List(xs) => CVal::Nat(xs.len() as u128),
            _ => CVal::Err,
        },
        CExpr::Index(e, i) => match (eval_c_expr(env, e), eval_c_expr(env, i)) {
            (CVal::List(xs), CVal::Nat(idx)) => xs
                .get(usize::try_from(idx).unwrap_or(usize::MAX))
                .cloned()
                .unwrap_or(CVal::Err),
            _ => CVal::Err,
        },
        CExpr::Add(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x.saturating_add(y)),
            _ => CVal::Err,
        },
        CExpr::Sub(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x.saturating_sub(y)),
            _ => CVal::Err,
        },
        CExpr::Mul(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x.saturating_mul(y)),
            _ => CVal::Err,
        },
        CExpr::Mod(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if y == 0 {
                    CVal::Err
                } else {
                    CVal::Nat(x % y)
                }
            }
            _ => CVal::Err,
        },
        CExpr::Xor(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x ^ y),
            _ => CVal::Err,
        },
        CExpr::BitAnd(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x & y),
            _ => CVal::Err,
        },
        CExpr::BitOr(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(x | y),
            _ => CVal::Err,
        },
        CExpr::Shl(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(
                u32::try_from(y)
                    .ok()
                    .and_then(|s| x.checked_shl(s))
                    .unwrap_or(0),
            ),
            _ => CVal::Err,
        },
        CExpr::Shr(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Nat(
                u32::try_from(y)
                    .ok()
                    .map(|s| x >> s)
                    .unwrap_or(0),
            ),
            _ => CVal::Err,
        },
        CExpr::Eq(a, b) => CVal::Bool(eval_c_expr(env, a) == eval_c_expr(env, b)),
        CExpr::Lt(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Bool(x < y),
            _ => CVal::Err,
        },
        CExpr::Le(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => CVal::Bool(x <= y),
            _ => CVal::Err,
        },
        CExpr::BNot(e) => match eval_c_expr(env, e) {
            CVal::Bool(b) => CVal::Bool(!b),
            _ => CVal::Err,
        },
        CExpr::BAnd(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Bool(x), CVal::Bool(y)) => CVal::Bool(x && y),
            _ => CVal::Err,
        },
        CExpr::BOr(a, b) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Bool(x), CVal::Bool(y)) => CVal::Bool(x || y),
            _ => CVal::Err,
        },
        CExpr::Ite(c, t, f) => match eval_c_expr(env, c) {
            CVal::Bool(true) => eval_c_expr(env, t),
            CVal::Bool(false) => eval_c_expr(env, f),
            _ => CVal::Err,
        },
        CExpr::LetIn { name, value, body } => {
            let v = eval_c_expr(env, value);
            eval_c_expr(&env_set(env.clone(), name, v), body)
        }
        CExpr::ModAdd(a, b, q) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if *q == 0 {
                    CVal::Err
                } else {
                    CVal::Nat((x + y) % (*q as u128))
                }
            }
            _ => CVal::Err,
        },
        CExpr::ModSub(a, b, q) => match (eval_c_expr(env, a), eval_c_expr(env, b)) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                let q = *q as u128;
                if q == 0 {
                    CVal::Err
                } else {
                    CVal::Nat((x + q - (y % q)) % q)
                }
            }
            _ => CVal::Err,
        },
        CExpr::Err => CVal::Err,
    }
}

pub fn eval_c_method(m: &CCMethod, args: &[CVal]) -> CVal {
    let env = bind_params(&m.params, args, Env::new());
    eval_c_expr(&env, &m.body)
}

pub fn eval_c_pre(m: &CCMethod, args: &[CVal]) -> bool {
    match &m.precondition {
        None => true,
        Some(e) => {
            let env = bind_params(&m.params, args, Env::new());
            eval_c_expr(&env, e) == CVal::Bool(true)
        }
    }
}

// ============================================================================
// 3. Domains, Finite Enumeration, Proof Shape Checker
// ============================================================================

fn domain_nat_only(d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(_) | CDomain::AnyNat)
}
fn domain_nat_below(q: u64, d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(bound) if *bound <= q)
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

fn list_cartesian(vals: &[CVal], n: u64) -> Vec<Vec<CVal>> {
    let mut acc = vec![Vec::new()];
    if n > 10_000 {
        return Vec::new();
    }
    for _ in 0..n {
        let mut next = Vec::new();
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
    acc
}

fn finite_values(d: &CDomain) -> Option<Vec<CVal>> {
    match d {
        CDomain::Nat(bound) => Some((0..(*bound as u128)).map(CVal::Nat).collect()),
        CDomain::Bool => Some(vec![CVal::Bool(false), CVal::Bool(true)]),
        CDomain::Pair(a, b) => {
            let xs = finite_values(a)?;
            let ys = finite_values(b)?;
            let mut out = Vec::new();
            for x in xs {
                for y in &ys {
                    out.push(CVal::Pair(Box::new(x.clone()), Box::new(y.clone())));
                }
            }
            Some(out)
        }
        CDomain::ListOf(elem, Some(n)) => {
            let xs = finite_values(elem)?;
            let rows = list_cartesian(&xs, *n);
            Some(rows.into_iter().map(CVal::List).collect())
        }
        CDomain::ListOf(_, None) | CDomain::AnyNat => None,
    }
}

fn domain_size_capped(cap: u128, d: &CDomain) -> Option<u128> {
    match d {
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
            let se = domain_size_capped(cap, elem)?;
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

fn check_pair_exhaustive(s: &CCScheme, k: &CVal, m: &CVal) -> bool {
    if !eval_c_pre(&s.encrypt, &[m.clone(), k.clone()]) {
        return true;
    }
    match eval_c_method(&s.encrypt, &[m.clone(), k.clone()]) {
        CVal::Err => false,
        c => {
            if !eval_c_pre(&s.decrypt, &[c.clone(), k.clone()]) {
                return true;
            }
            match eval_c_method(&s.decrypt, &[c, k.clone()]) {
                CVal::Err => false,
                out => out == *m,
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
    sk.saturating_mul(sm) <= CORRECT_MAX_EXHAUSTIVE
}

fn exhaustive_check(s: &CCScheme) -> bool {
    let (Some(sk), Some(sm)) = (
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.key_domain),
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.msg_domain),
    ) else {
        return false;
    };
    if sk.saturating_mul(sm) > CORRECT_MAX_EXHAUSTIVE {
        return false;
    }
    let (Some(ks), Some(ms)) = (finite_values(&s.key_domain), finite_values(&s.msg_domain))
    else {
        return false;
    };
    ks.iter()
        .all(|k| ms.iter().all(|m| check_pair_exhaustive(s, k, m)))
}

pub fn check_correct_proof(s: &CCScheme, proof: &CorrectProof) -> bool {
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
        | CExpr::Err => {}
        CExpr::Fst(a)
        | CExpr::Snd(a)
        | CExpr::Len(a)
        | CExpr::BNot(a) => validate_expr(a, depth + 1, nodes)?,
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
        | "with" | "fun" | "let" | "if" | "then" | "else" => format!("po_{s}"),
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
    }
}

pub fn emit_lean_v3_correct_module(cert: &ProofCertificateV3Correct) -> String {
    let thm_id = sanitize_lean_ident(&cert.theorem_name);
    let core_id = format!("{thm_id}_core");
    let proof_id = format!("{thm_id}_proof");
    let mut out = String::new();
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_correct::emit_lean_v3_correct_module\n");
    out.push_str(&format!("  Obligation: {} (scheme `{}`)\n", cert.theorem_name, cert.scheme_name));
    out.push_str(&format!("  Core BLAKE3: {}\n", cert.core_blake3));
    out.push_str(&format!("  Proof method: {}\n", cert.proof.kind_label()));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3Correct\n\n");
    out.push_str(&format!("def {core_id} : CCScheme := {{\n"));
    out.push_str(&format!("  schemeName := {},\n", lean_quote(&cert.core.scheme_name)));
    out.push_str(&format!("  kind := {},\n", cert.core.kind.as_lean()));
    out.push_str(&format!("  keyDomain := {},\n", emit_lean_domain(&cert.core.key_domain)));
    out.push_str(&format!("  msgDomain := {},\n", emit_lean_domain(&cert.core.msg_domain)));
    out.push_str(&format!("  encrypt := {},\n", emit_lean_method(&cert.core.encrypt)));
    out.push_str(&format!("  decrypt := {}\n", emit_lean_method(&cert.core.decrypt)));
    out.push_str("}\n\n");
    out.push_str(&format!("def {proof_id} : CorrectProof := {}\n\n", emit_lean_proof(&cert.proof)));
    out.push_str(&format!(
        "theorem {thm_id} : CorrectObligation {core_id} := by\n  apply checkProof_sound {core_id} {proof_id}\n  decide\n\n"
    ));
    out.push_str(&format!("#print axioms {thm_id}\n"));
    out
}
