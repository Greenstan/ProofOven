#![forbid(unsafe_code)]

//! Pillar 6.2 — Clean-Room Unbounded Observational / Trace Equivalence Engine
//! (DeepSec / Tamarin diff-mode class) + CCSA Shared `.oven` Protocol IR Lowering.
//!
//! Pure-Rust, `wasm32`-compatible implementation reusing `symbolic_msr`'s equational
//! term algebra (`Term`, `Subst`, `apply_subst`, `unify_equational`):
//! - Equational theories: Diffie–Hellman commutativity & inverse cancellation,
//!   XOR AC-cancellation, symmetric/asymmetric encryption, digital signatures,
//!   cryptographic hashing, KDFs, and bilinear pairings (`pair_e`).
//! - Active Dolev–Yao frame static-equivalence checker (destructor asymmetry,
//!   equality tests, XOR cancellation, DH/pairing relations, constructor synthesis).
//! - Stateful trace-equivalence search with provably sound Partial-Order Reduction
//!   (DeepSec negative/positive phase compression, configurable via `use_por: bool`)
//!   and deterministic parallel frontier exploration (`rayon` on native, sequential
//!   on `wasm32`).
//! - Explicit deterministic safety budgets (`max_nodes`, `max_depth`, `max_mem_mb`,
//!   `timeout_ms`, `max_term_size`) — never OOMs or panics.
//! - Independent concrete re-execution of every distinguishing witness.
//! - CCSA Shared Protocol IR Lowering from `.oven` `TopDecl::Protocol` (single protocol
//!   with `diff(L, R)` annotations OR paired Left/Right protocols).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use proofoven_ir::TypedIr;
use proofoven_syntax::{BinOp, Expr, Pattern, ProtoStmt, Spanned, Stmt, TopDecl, UnaryOp};
#[cfg(all(feature = "parallel", not(target_arch = "wasm32")))]
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::symbolic_msr::{
    apply_subst, compose_subst, lower_ir_to_msr_models, unify_equational, LoweredProtocolModel,
    Subst, Term,
};

// ============================================================================
// 1. Bi-Terms (`diff[left, right]`) & Safe Bounded Normalization
// ============================================================================

/// A bi-term representing `diff[left, right]` in observational / trace equivalence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BiTerm {
    pub left: Term,
    pub right: Term,
}

impl BiTerm {
    pub fn same(term: Term) -> Self {
        Self {
            left: term.clone(),
            right: term,
        }
    }

    pub fn diff(left: Term, right: Term) -> Self {
        Self { left, right }
    }

    pub fn var(name: impl Into<String>) -> Self {
        Self::same(Term::var(name))
    }

    pub fn fresh(name: impl Into<String>, id: u32) -> Self {
        Self::same(Term::fresh(name, id))
    }

    pub fn pub_const(name: impl Into<String>) -> Self {
        Self::same(Term::pub_const(name))
    }

    pub fn pair(a: BiTerm, b: BiTerm) -> Self {
        Self {
            left: Term::pair(a.left, b.left),
            right: Term::pair(a.right, b.right),
        }
    }

    pub fn tuple(items: Vec<BiTerm>) -> Self {
        let left = Term::tuple(items.iter().map(|i| i.left.clone()).collect());
        let right = Term::tuple(items.into_iter().map(|i| i.right).collect());
        Self { left, right }
    }

    pub fn senc(msg: BiTerm, key: BiTerm) -> Self {
        Self {
            left: Term::senc(msg.left, key.left),
            right: Term::senc(msg.right, key.right),
        }
    }

    pub fn sdec(ct: BiTerm, key: BiTerm) -> Self {
        Self {
            left: Term::sdec(ct.left, key.left),
            right: Term::sdec(ct.right, key.right),
        }
    }

    pub fn aenc(msg: BiTerm, pk: BiTerm) -> Self {
        Self {
            left: Term::aenc(msg.left, pk.left),
            right: Term::aenc(msg.right, pk.right),
        }
    }

    pub fn adec(ct: BiTerm, sk: BiTerm) -> Self {
        Self {
            left: Term::adec(ct.left, sk.left),
            right: Term::adec(ct.right, sk.right),
        }
    }

    pub fn sign(msg: BiTerm, sk: BiTerm) -> Self {
        Self {
            left: Term::sign(msg.left, sk.left),
            right: Term::sign(msg.right, sk.right),
        }
    }

    pub fn open_sig(sig: BiTerm, pk: BiTerm) -> Self {
        Self {
            left: Term::open_sig(sig.left, pk.left),
            right: Term::open_sig(sig.right, pk.right),
        }
    }

    pub fn verify_sig(sig: BiTerm, msg: BiTerm, pk: BiTerm) -> Self {
        Self {
            left: Term::verify_sig(sig.left, msg.left, pk.left),
            right: Term::verify_sig(sig.right, msg.right, pk.right),
        }
    }

    pub fn hash(msg: BiTerm) -> Self {
        Self {
            left: Term::hash(msg.left),
            right: Term::hash(msg.right),
        }
    }

    pub fn pk(sk: BiTerm) -> Self {
        Self {
            left: Term::pk(sk.left),
            right: Term::pk(sk.right),
        }
    }

    pub fn dh_exp(base: BiTerm, exp: BiTerm) -> Self {
        Self {
            left: Term::dh_exp(base.left, exp.left),
            right: Term::dh_exp(base.right, exp.right),
        }
    }

    pub fn xor(lhs: BiTerm, rhs: BiTerm) -> Self {
        Self {
            left: Term::xor(lhs.left, rhs.left),
            right: Term::xor(lhs.right, rhs.right),
        }
    }

    pub fn kdf(args: Vec<BiTerm>) -> Self {
        let left = Term::kdf(args.iter().map(|a| a.left.clone()).collect());
        let right = Term::kdf(args.into_iter().map(|a| a.right).collect());
        Self { left, right }
    }

    pub fn pair_e(a: BiTerm, b: BiTerm) -> Self {
        Self {
            left: Term::pair_e(a.left, b.left),
            right: Term::pair_e(a.right, b.right),
        }
    }

    pub fn app(name: impl Into<String>, args: Vec<BiTerm>) -> Self {
        let n = name.into();
        let left = Term::app(n.clone(), args.iter().map(|a| a.left.clone()).collect());
        let right = Term::app(n, args.into_iter().map(|a| a.right).collect());
        Self { left, right }
    }

    pub fn fst(p: BiTerm) -> Self {
        Self {
            left: Term::fst(p.left),
            right: Term::fst(p.right),
        }
    }

    pub fn snd(p: BiTerm) -> Self {
        Self {
            left: Term::snd(p.left),
            right: Term::snd(p.right),
        }
    }

    pub fn normalize(&self) -> Self {
        Self {
            left: self.left.normalize(),
            right: self.right.normalize(),
        }
    }

    pub fn apply_envs(
        &self,
        left_env: &Subst,
        right_env: &Subst,
        max_term_size: usize,
    ) -> Result<BiTerm, String> {
        let l = apply_subst_bounded(&self.left, left_env, max_term_size)?;
        let r = apply_subst_bounded(&self.right, right_env, max_term_size)?;
        Ok(BiTerm { left: l, right: r })
    }
}

/// Apply substitution with strict term-size / depth guards so cyclic or exponential
/// substitutions terminate cleanly with `Err` instead of OOMing or overflowing the stack.
fn apply_subst_bounded(term: &Term, subst: &Subst, max_size: usize) -> Result<Term, String> {
    fn rec(term: &Term, subst: &Subst, depth: usize, budget: &mut usize) -> Result<Term, String> {
        if depth > 64 {
            return Err("term substitution depth limit exceeded (possible cyclic term)".to_string());
        }
        if *budget == 0 {
            return Err("term size budget exceeded during substitution".to_string());
        }
        *budget -= 1;
        match term {
            Term::Var(v) => match subst.get(v) {
                Some(rep) => {
                    let s = rep.size();
                    if s > *budget + 1 {
                        return Err("substituted term exceeds max_term_size budget".to_string());
                    }
                    *budget = budget.saturating_sub(s.saturating_sub(1));
                    Ok(rep.clone())
                }
                None => Ok(Term::Var(v.clone())),
            },
            Term::Fresh(_, _) | Term::Pub(_) => Ok(term.clone()),
            Term::Hash(a) => Ok(Term::hash(rec(a, subst, depth + 1, budget)?)),
            Term::Pair(a, b) => Ok(Term::pair(
                rec(a, subst, depth + 1, budget)?,
                rec(b, subst, depth + 1, budget)?,
            )),
            Term::AEnc(m, k) => Ok(Term::aenc(
                rec(m, subst, depth + 1, budget)?,
                rec(k, subst, depth + 1, budget)?,
            )),
            Term::SEnc(m, k) => Ok(Term::senc(
                rec(m, subst, depth + 1, budget)?,
                rec(k, subst, depth + 1, budget)?,
            )),
            Term::Sign(m, k) => Ok(Term::sign(
                rec(m, subst, depth + 1, budget)?,
                rec(k, subst, depth + 1, budget)?,
            )),
            Term::DhExp(b, e) => Ok(Term::dh_exp(
                rec(b, subst, depth + 1, budget)?,
                rec(e, subst, depth + 1, budget)?,
            )),
            Term::Xor(a, b) => Ok(Term::xor(
                rec(a, subst, depth + 1, budget)?,
                rec(b, subst, depth + 1, budget)?,
            )),
            Term::Kdf(args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(rec(a, subst, depth + 1, budget)?);
                }
                Ok(Term::kdf(out))
            }
            Term::App(n, args) => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(rec(a, subst, depth + 1, budget)?);
                }
                Ok(Term::app(n.clone(), out))
            }
        }
    }

    let mut remaining = max_size.max(16);
    let raw = rec(term, subst, 0, &mut remaining)?;
    let norm = raw.normalize();
    if norm.size() > max_size.max(16) {
        return Err("normalized term exceeds max_term_size budget".to_string());
    }
    Ok(norm)
}

/// Check whether a ground/symbolic term contains an unreduced destructor at top level.
fn is_unreduced_destructor(t: &Term) -> bool {
    matches!(
        t,
        Term::App(name, _)
            if matches!(
                name.as_str(),
                "fst" | "snd" | "sdec" | "adec" | "open_sig" | "verify"
            )
    )
}

// ============================================================================
// 2. Attacker Recipes & Executable Evaluation on Frames
// ============================================================================

/// A concrete intruder recipe over frame handles `ax_0, ax_1, ...`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Recipe {
    Handle(usize),
    Pub(String),
    FreshAdv(String),
    Pair(Box<Recipe>, Box<Recipe>),
    Fst(Box<Recipe>),
    Snd(Box<Recipe>),
    SEnc(Box<Recipe>, Box<Recipe>),
    SDec(Box<Recipe>, Box<Recipe>),
    AEnc(Box<Recipe>, Box<Recipe>),
    ADec(Box<Recipe>, Box<Recipe>),
    Sign(Box<Recipe>, Box<Recipe>),
    OpenSig(Box<Recipe>, Box<Recipe>),
    VerifySig(Box<Recipe>, Box<Recipe>, Box<Recipe>),
    Hash(Box<Recipe>),
    Pk(Box<Recipe>),
    DhExp(Box<Recipe>, Box<Recipe>),
    Xor(Box<Recipe>, Box<Recipe>),
    Kdf(Vec<Recipe>),
    PairE(Box<Recipe>, Box<Recipe>),
    App(String, Vec<Recipe>),
}

impl Recipe {
    pub fn handle(idx: usize) -> Self {
        Recipe::Handle(idx)
    }

    pub fn pub_const(name: impl Into<String>) -> Self {
        Recipe::Pub(name.into())
    }

    pub fn fresh_adv(name: impl Into<String>) -> Self {
        Recipe::FreshAdv(name.into())
    }

    pub fn pair(a: Recipe, b: Recipe) -> Self {
        Recipe::Pair(Box::new(a), Box::new(b))
    }

    pub fn fst(r: Recipe) -> Self {
        Recipe::Fst(Box::new(r))
    }

    pub fn snd(r: Recipe) -> Self {
        Recipe::Snd(Box::new(r))
    }

    pub fn senc(m: Recipe, k: Recipe) -> Self {
        Recipe::SEnc(Box::new(m), Box::new(k))
    }

    pub fn sdec(ct: Recipe, k: Recipe) -> Self {
        Recipe::SDec(Box::new(ct), Box::new(k))
    }

    pub fn aenc(m: Recipe, pk: Recipe) -> Self {
        Recipe::AEnc(Box::new(m), Box::new(pk))
    }

    pub fn adec(ct: Recipe, sk: Recipe) -> Self {
        Recipe::ADec(Box::new(ct), Box::new(sk))
    }

    pub fn sign(m: Recipe, sk: Recipe) -> Self {
        Recipe::Sign(Box::new(m), Box::new(sk))
    }

    pub fn open_sig(sig: Recipe, pk: Recipe) -> Self {
        Recipe::OpenSig(Box::new(sig), Box::new(pk))
    }

    pub fn verify_sig(sig: Recipe, m: Recipe, pk: Recipe) -> Self {
        Recipe::VerifySig(Box::new(sig), Box::new(m), Box::new(pk))
    }

    pub fn hash(m: Recipe) -> Self {
        Recipe::Hash(Box::new(m))
    }

    pub fn pk(sk: Recipe) -> Self {
        Recipe::Pk(Box::new(sk))
    }

    pub fn dh_exp(base: Recipe, exp: Recipe) -> Self {
        Recipe::DhExp(Box::new(base), Box::new(exp))
    }

    pub fn xor(lhs: Recipe, rhs: Recipe) -> Self {
        Recipe::Xor(Box::new(lhs), Box::new(rhs))
    }

    pub fn kdf(args: Vec<Recipe>) -> Self {
        Recipe::Kdf(args)
    }

    pub fn pair_e(a: Recipe, b: Recipe) -> Self {
        Recipe::PairE(Box::new(a), Box::new(b))
    }

    pub fn app(name: impl Into<String>, args: Vec<Recipe>) -> Self {
        Recipe::App(name.into(), args)
    }

    pub fn size(&self) -> usize {
        match self {
            Recipe::Handle(_) | Recipe::Pub(_) | Recipe::FreshAdv(_) => 1,
            Recipe::Fst(r) | Recipe::Snd(r) | Recipe::Hash(r) | Recipe::Pk(r) => 1 + r.size(),
            Recipe::Pair(a, b)
            | Recipe::SEnc(a, b)
            | Recipe::SDec(a, b)
            | Recipe::AEnc(a, b)
            | Recipe::ADec(a, b)
            | Recipe::Sign(a, b)
            | Recipe::OpenSig(a, b)
            | Recipe::DhExp(a, b)
            | Recipe::Xor(a, b)
            | Recipe::PairE(a, b) => 1 + a.size() + b.size(),
            Recipe::VerifySig(a, b, c) => 1 + a.size() + b.size() + c.size(),
            Recipe::Kdf(args) | Recipe::App(_, args) => {
                1 + args.iter().map(Recipe::size).sum::<usize>()
            }
        }
    }

    /// Evaluate a recipe concretely against `frame`, enforcing strict destructor semantics
    /// and bounded normalized term size.
    pub fn eval(&self, frame: &[Term], max_term_size: usize) -> Result<Term, RecipeEvalError> {
        self.eval_rec(frame, max_term_size, 0)
    }

    fn eval_rec(
        &self,
        frame: &[Term],
        max_term_size: usize,
        depth: usize,
    ) -> Result<Term, RecipeEvalError> {
        if depth > 64 {
            return Err(RecipeEvalError::TermSizeExceeded);
        }
        let res = match self {
            Recipe::Handle(idx) => frame
                .get(*idx)
                .cloned()
                .ok_or(RecipeEvalError::InvalidHandle(*idx))?
                .normalize(),
            Recipe::Pub(s) => Term::Pub(s.clone()),
            Recipe::FreshAdv(s) => Term::Pub(format!("adv_{s}")),
            Recipe::Pair(a, b) => Term::pair(
                a.eval_rec(frame, max_term_size, depth + 1)?,
                b.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::Fst(r) => {
                let v = r.eval_rec(frame, max_term_size, depth + 1)?;
                match v {
                    Term::Pair(a, _) => (*a).normalize(),
                    _ => return Err(RecipeEvalError::DestructorFailed("fst")),
                }
            }
            Recipe::Snd(r) => {
                let v = r.eval_rec(frame, max_term_size, depth + 1)?;
                match v {
                    Term::Pair(_, b) => (*b).normalize(),
                    _ => return Err(RecipeEvalError::DestructorFailed("snd")),
                }
            }
            Recipe::SEnc(m, k) => Term::senc(
                m.eval_rec(frame, max_term_size, depth + 1)?,
                k.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::SDec(ct, k) => {
                let ctv = ct.eval_rec(frame, max_term_size, depth + 1)?;
                let kv = k.eval_rec(frame, max_term_size, depth + 1)?;
                match ctv {
                    Term::SEnc(m, k1) if k1.eq_modulo(&kv) => (*m).normalize(),
                    _ => return Err(RecipeEvalError::DestructorFailed("sdec")),
                }
            }
            Recipe::AEnc(m, pk) => Term::aenc(
                m.eval_rec(frame, max_term_size, depth + 1)?,
                pk.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::ADec(ct, sk) => {
                let ctv = ct.eval_rec(frame, max_term_size, depth + 1)?;
                let skv = sk.eval_rec(frame, max_term_size, depth + 1)?;
                let expected_pk = Term::pk(skv).normalize();
                match ctv {
                    Term::AEnc(m, pk) if pk.eq_modulo(&expected_pk) => (*m).normalize(),
                    _ => return Err(RecipeEvalError::DestructorFailed("adec")),
                }
            }
            Recipe::Sign(m, sk) => Term::sign(
                m.eval_rec(frame, max_term_size, depth + 1)?,
                sk.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::OpenSig(sig, pk) => {
                let sigv = sig.eval_rec(frame, max_term_size, depth + 1)?;
                let pkv = pk.eval_rec(frame, max_term_size, depth + 1)?;
                match sigv {
                    Term::Sign(m, sk) if Term::pk((*sk).clone()).eq_modulo(&pkv) => {
                        (*m).normalize()
                    }
                    _ => return Err(RecipeEvalError::DestructorFailed("open_sig")),
                }
            }
            Recipe::VerifySig(sig, msg, pk) => {
                let sigv = sig.eval_rec(frame, max_term_size, depth + 1)?;
                let msgv = msg.eval_rec(frame, max_term_size, depth + 1)?;
                let pkv = pk.eval_rec(frame, max_term_size, depth + 1)?;
                match sigv {
                    Term::Sign(m, sk)
                        if m.eq_modulo(&msgv) && Term::pk((*sk).clone()).eq_modulo(&pkv) =>
                    {
                        Term::pub_const("true")
                    }
                    _ => return Err(RecipeEvalError::DestructorFailed("verify")),
                }
            }
            Recipe::Hash(m) => Term::hash(m.eval_rec(frame, max_term_size, depth + 1)?).normalize(),
            Recipe::Pk(sk) => Term::pk(sk.eval_rec(frame, max_term_size, depth + 1)?).normalize(),
            Recipe::DhExp(b, e) => Term::dh_exp(
                b.eval_rec(frame, max_term_size, depth + 1)?,
                e.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::Xor(a, b) => Term::xor(
                a.eval_rec(frame, max_term_size, depth + 1)?,
                b.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::Kdf(args) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(a.eval_rec(frame, max_term_size, depth + 1)?);
                }
                Term::kdf(vals).normalize()
            }
            Recipe::PairE(a, b) => Term::pair_e(
                a.eval_rec(frame, max_term_size, depth + 1)?,
                b.eval_rec(frame, max_term_size, depth + 1)?,
            )
            .normalize(),
            Recipe::App(name, args) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(a.eval_rec(frame, max_term_size, depth + 1)?);
                }
                let t = Term::app(name.clone(), vals).normalize();
                if is_unreduced_destructor(&t) {
                    return Err(RecipeEvalError::DestructorFailed("app_destructor"));
                }
                t
            }
        };

        if res.size() > max_term_size.max(16) {
            return Err(RecipeEvalError::TermSizeExceeded);
        }
        Ok(res)
    }
}

impl fmt::Display for Recipe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Recipe::Handle(i) => write!(f, "ax_{i}"),
            Recipe::Pub(s) => write!(f, "{s}"),
            Recipe::FreshAdv(s) => write!(f, "adv_{s}"),
            Recipe::Pair(a, b) => write!(f, "<{a}, {b}>"),
            Recipe::Fst(r) => write!(f, "fst({r})"),
            Recipe::Snd(r) => write!(f, "snd({r})"),
            Recipe::SEnc(m, k) => write!(f, "senc({m}, {k})"),
            Recipe::SDec(c, k) => write!(f, "sdec({c}, {k})"),
            Recipe::AEnc(m, k) => write!(f, "aenc({m}, {k})"),
            Recipe::ADec(c, k) => write!(f, "adec({c}, {k})"),
            Recipe::Sign(m, k) => write!(f, "sign({m}, {k})"),
            Recipe::OpenSig(s, k) => write!(f, "open_sig({s}, {k})"),
            Recipe::VerifySig(s, m, k) => write!(f, "verify({s}, {m}, {k})"),
            Recipe::Hash(m) => write!(f, "H({m})"),
            Recipe::Pk(k) => write!(f, "pk({k})"),
            Recipe::DhExp(b, e) => write!(f, "exp({b}, {e})"),
            Recipe::Xor(a, b) => write!(f, "({a} ^ {b})"),
            Recipe::Kdf(args) => {
                write!(f, "kdf(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Recipe::PairE(a, b) => write!(f, "pair_e({a}, {b})"),
            Recipe::App(n, args) => {
                write!(f, "{n}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RecipeEvalError {
    InvalidHandle(usize),
    DestructorFailed(&'static str),
    TermSizeExceeded,
}

/// An executable static-equivalence distinguishing test on a bi-frame.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RecipeTest {
    /// Both recipes succeed on both sides, and `eval_L(lhs) == eval_L(rhs)` differs from
    /// `eval_R(lhs) == eval_R(rhs)`.
    Equality(Recipe, Recipe),
    /// Destructor/evaluation succeeds on exactly one side and fails on the other.
    DestructorSuccess(Recipe),
}

impl fmt::Display for RecipeTest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecipeTest::Equality(a, b) => write!(f, "({a} == {b})"),
            RecipeTest::DestructorSuccess(r) => write!(f, "succeeds({r})"),
        }
    }
}

/// Verified static-equivalence counterexample witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticDiffWitness {
    pub test: RecipeTest,
    pub left_outcome: String,
    pub right_outcome: String,
    pub explanation: String,
    pub reexecuted_verified: bool,
}

impl RecipeTest {
    /// Independently evaluate this distinguishing test against `(left_frame, right_frame)`.
    /// Returns `Some(StaticDiffWitness)` with `reexecuted_verified = true` iff it genuinely
    /// distinguishes the two frames.
    pub fn verify_on_frames(
        &self,
        left_frame: &[Term],
        right_frame: &[Term],
        max_term_size: usize,
    ) -> Option<StaticDiffWitness> {
        match self {
            RecipeTest::Equality(r1, r2) => {
                let l1 = r1.eval(left_frame, max_term_size).ok()?;
                let l2 = r2.eval(left_frame, max_term_size).ok()?;
                let rt1 = r1.eval(right_frame, max_term_size).ok()?;
                let rt2 = r2.eval(right_frame, max_term_size).ok()?;
                let eq_l = l1.eq_modulo(&l2);
                let eq_r = rt1.eq_modulo(&rt2);
                if eq_l != eq_r {
                    Some(StaticDiffWitness {
                        test: self.clone(),
                        left_outcome: format!("{eq_l} ({l1} vs {l2})"),
                        right_outcome: format!("{eq_r} ({rt1} vs {rt2})"),
                        explanation: format!(
                            "Equality test `{r1} == {r2}` evaluates to `{eq_l}` on Left \
                             but `{eq_r}` on Right"
                        ),
                        reexecuted_verified: true,
                    })
                } else {
                    None
                }
            }
            RecipeTest::DestructorSuccess(r) => {
                let l = r.eval(left_frame, max_term_size);
                let rt = r.eval(right_frame, max_term_size);
                if l.is_ok() != rt.is_ok() {
                    let left_outcome = match &l {
                        Ok(t) => format!("Ok({t})"),
                        Err(e) => format!("Fail({e:?})"),
                    };
                    let right_outcome = match &rt {
                        Ok(t) => format!("Ok({t})"),
                        Err(e) => format!("Fail({e:?})"),
                    };
                    Some(StaticDiffWitness {
                        test: self.clone(),
                        left_outcome: left_outcome.clone(),
                        right_outcome: right_outcome.clone(),
                        explanation: format!(
                            "Destructor recipe `{r}` evaluates to `{left_outcome}` on Left \
                             but `{right_outcome}` on Right"
                        ),
                        reexecuted_verified: true,
                    })
                } else {
                    None
                }
            }
        }
    }
}

// ============================================================================
// 3. Frame Static-Equivalence Checker
// ============================================================================

/// Verdict from checking static equivalence of two Dolev–Yao frames.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StaticEquivResult {
    Equivalent { derived_terms: usize },
    Distinguished(StaticDiffWitness),
}

/// Derived deductive entry in a bi-frame closure.
#[derive(Debug, Clone)]
struct BiEntry {
    recipe: Recipe,
    left: Term,
    right: Term,
}

/// Check static equivalence of two frames `(left_frame, right_frame)` under Dolev–Yao
/// equational theories (DH commutativity, XOR cancellation, symmetric/asymmetric encryption,
/// signing, hashing, KDFs, and optional bilinear pairings).
pub fn check_static_equivalence(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    max_terms: usize,
    max_term_size: usize,
) -> StaticEquivResult {
    if left_frame.len() != right_frame.len() {
        let idx = left_frame.len().min(right_frame.len());
        let test = RecipeTest::DestructorSuccess(Recipe::Handle(idx));
        if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
            return StaticEquivResult::Distinguished(w);
        }
    }

    let left_norm: Vec<Term> = left_frame.iter().map(Term::normalize).collect();
    let right_norm: Vec<Term> = right_frame.iter().map(Term::normalize).collect();

    let (entries, early_witness) = compute_biframe_closure(
        &left_norm,
        &right_norm,
        public_names,
        enable_pairings,
        max_terms.max(32),
        max_term_size.max(32),
    );
    if let Some(w) = early_witness {
        return StaticEquivResult::Distinguished(w);
    }

    // 1. Check all pairwise equalities across derived entries.
    if let Some(w) = find_equality_mismatch(&entries, &left_norm, &right_norm, max_term_size) {
        return StaticEquivResult::Distinguished(w);
    }

    // 2. Targeted constructor synthesis against every entry (left and right sides):
    //    If the attacker can synthesize an opaque term `l_i` (e.g., `H(v)`, `senc(m, k)`,
    //    `exp(g^a, b)`, `pair(x, y)`, `a ^ b`) from known entries via recipe `r_syn`,
    //    test `Equality(r_i, r_syn)`.
    for entry in &entries {
        if let Some(r_syn) = synthesize_for_term(&entry.left, true, &entries, 0) {
            if r_syn != entry.recipe {
                let test = RecipeTest::Equality(entry.recipe.clone(), r_syn);
                if let Some(w) = test.verify_on_frames(&left_norm, &right_norm, max_term_size) {
                    return StaticEquivResult::Distinguished(w);
                }
            }
        }
        if let Some(r_syn) = synthesize_for_term(&entry.right, false, &entries, 0) {
            if r_syn != entry.recipe {
                let test = RecipeTest::Equality(entry.recipe.clone(), r_syn);
                if let Some(w) = test.verify_on_frames(&left_norm, &right_norm, max_term_size) {
                    return StaticEquivResult::Distinguished(w);
                }
            }
        }
    }

    // 3. Bilinear pairing distinguishing tests (when enabled or pairing terms appear in frame):
    let has_pairing_or_dh = enable_pairings
        || left_norm.iter().chain(right_norm.iter()).any(|t| {
            term_contains_fn(t, "pair_e") || (enable_pairings && term_contains_dh(t))
        });
    if has_pairing_or_dh {
        let dh_indices: Vec<usize> = entries
            .iter()
            .enumerate()
            .filter(|(_, e)| {
                matches!(e.left, Term::DhExp(_, _) | Term::Pub(_))
                    || matches!(e.right, Term::DhExp(_, _) | Term::Pub(_))
            })
            .take(16)
            .map(|(i, _)| i)
            .collect();
        let mut paired: Vec<BiEntry> = Vec::new();
        for &i in &dh_indices {
            for &j in &dh_indices {
                if paired.len() >= 128 {
                    break;
                }
                let r = Recipe::pair_e(entries[i].recipe.clone(), entries[j].recipe.clone());
                let lt = Term::pair_e(entries[i].left.clone(), entries[j].left.clone()).normalize();
                let rt =
                    Term::pair_e(entries[i].right.clone(), entries[j].right.clone()).normalize();
                if lt.size() <= max_term_size && rt.size() <= max_term_size {
                    paired.push(BiEntry {
                        recipe: r,
                        left: lt,
                        right: rt,
                    });
                }
            }
        }
        let mut all = entries.clone();
        all.extend(paired);
        if let Some(w) = find_equality_mismatch(&all, &left_norm, &right_norm, max_term_size) {
            return StaticEquivResult::Distinguished(w);
        }
    }

    StaticEquivResult::Equivalent {
        derived_terms: entries.len(),
    }
}

fn find_equality_mismatch(
    entries: &[BiEntry],
    left_frame: &[Term],
    right_frame: &[Term],
    max_term_size: usize,
) -> Option<StaticDiffWitness> {
    for i in 0..entries.len() {
        for j in (i + 1)..entries.len() {
            let eq_l = entries[i].left == entries[j].left;
            let eq_r = entries[i].right == entries[j].right;
            if eq_l != eq_r {
                let test =
                    RecipeTest::Equality(entries[i].recipe.clone(), entries[j].recipe.clone());
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return Some(w);
                }
            }
        }
    }
    None
}

fn compute_biframe_closure(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    max_terms: usize,
    max_term_size: usize,
) -> (Vec<BiEntry>, Option<StaticDiffWitness>) {
    let mut entries: Vec<BiEntry> = Vec::new();
    let mut seen: BTreeSet<(Term, Term)> = BTreeSet::new();

    let push_entry = |entries: &mut Vec<BiEntry>,
                      seen: &mut BTreeSet<(Term, Term)>,
                      recipe: Recipe,
                      left: Term,
                      right: Term| {
        if entries.len() >= max_terms {
            return false;
        }
        if left.size() > max_term_size || right.size() > max_term_size {
            return false;
        }
        if seen.insert((left.clone(), right.clone())) {
            entries.push(BiEntry {
                recipe,
                left,
                right,
            });
            true
        } else {
            false
        }
    };

    // Frame handles ax_0 .. ax_{n-1}.
    for i in 0..left_frame.len().min(right_frame.len()) {
        // Keep EVERY handle even if two handles have the exact same (L, R) pair,
        // wait: if two handles have the same (L, R) pair we still want equality checks
        // if another handle differs; deduplicating (L, R) only drops identical-on-both-sides duplicates.
        // Still, check if any prior handle already distinguishes against handle i!
        let li = left_frame[i].clone();
        let ri = right_frame[i].clone();
        for prev in &entries {
            if (prev.left == li) != (prev.right == ri) {
                let test = RecipeTest::Equality(prev.recipe.clone(), Recipe::Handle(i));
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return (entries, Some(w));
                }
            }
        }
        push_entry(&mut entries, &mut seen, Recipe::Handle(i), li, ri);
    }

    // Standard public constants + protocol public names.
    for std_pub in ["zero", "one", "g", "true"] {
        let t = Term::pub_const(std_pub);
        push_entry(
            &mut entries,
            &mut seen,
            Recipe::pub_const(std_pub),
            t.clone(),
            t,
        );
    }
    for name in public_names {
        let t = Term::pub_const(name);
        push_entry(
            &mut entries,
            &mut seen,
            Recipe::pub_const(name),
            t.clone(),
            t,
        );
    }

    let has_xor = left_frame
        .iter()
        .chain(right_frame.iter())
        .any(term_contains_xor);
    let has_dh = enable_pairings
        || left_frame
            .iter()
            .chain(right_frame.iter())
            .any(term_contains_dh);

    // Fixpoint destructor + algebraic cancellation closure.
    for _round in 0..16 {
        let prev_len = entries.len();
        let snapshot = entries.clone();

        // (a) Projections Fst/Snd
        for e in &snapshot {
            let l_pair = matches!(&e.left, Term::Pair(_, _));
            let r_pair = matches!(&e.right, Term::Pair(_, _));
            if l_pair != r_pair {
                let test = RecipeTest::DestructorSuccess(Recipe::fst(e.recipe.clone()));
                if let Some(w) = test.verify_on_frames(left_frame, right_frame, max_term_size) {
                    return (entries, Some(w));
                }
            }
            if let (Term::Pair(la, lb), Term::Pair(ra, rb)) = (&e.left, &e.right) {
                push_entry(
                    &mut entries,
                    &mut seen,
                    Recipe::fst(e.recipe.clone()),
                    (**la).clone(),
                    (**ra).clone(),
                );
                push_entry(
                    &mut entries,
                    &mut seen,
                    Recipe::snd(e.recipe.clone()),
                    (**lb).clone(),
                    (**rb).clone(),
                );
            }
        }

        // (b) Symmetric decryption SDec
        for ct in &snapshot {
            if matches!(ct.left, Term::SEnc(_, _)) || matches!(ct.right, Term::SEnc(_, _)) {
                let mut candidate_keys: Vec<(Recipe, Term, Term)> = snapshot
                    .iter()
                    .map(|k| (k.recipe.clone(), k.left.clone(), k.right.clone()))
                    .collect();
                // Also synthesize derived encryption keys (e.g. `kdf(k, n, ad)`) from known
                // frame entries and public constants so AEAD ciphertexts open when all key
                // ingredients are attacker-computable.
                if let Term::SEnc(_, k_l) = &ct.left {
                    if !matches!(k_l.as_ref(), Term::Fresh(_, _) | Term::Var(_))
                        && !snapshot.iter().any(|e| e.left == **k_l)
                    {
                        if let Some(rk) = synthesize_for_term(k_l, true, &snapshot, 0) {
                            if let Ok(kr) = rk.eval(right_frame, max_term_size) {
                                candidate_keys.push((rk, (**k_l).clone(), kr));
                            }
                        }
                    }
                }
                if let Term::SEnc(_, k_r) = &ct.right {
                    if !matches!(k_r.as_ref(), Term::Fresh(_, _) | Term::Var(_))
                        && !snapshot.iter().any(|e| e.right == **k_r)
                    {
                        if let Some(rk) = synthesize_for_term(k_r, false, &snapshot, 0) {
                            if let Ok(kl) = rk.eval(left_frame, max_term_size) {
                                candidate_keys.push((rk, kl, (**k_r).clone()));
                            }
                        }
                    }
                }
                for (k_recipe, k_left, k_right) in &candidate_keys {
                    let l_ok = match &ct.left {
                        Term::SEnc(m, k) if k.eq_modulo(k_left) => Some((**m).clone()),
                        _ => None,
                    };
                    let r_ok = match &ct.right {
                        Term::SEnc(m, k) if k.eq_modulo(k_right) => Some((**m).clone()),
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::sdec(
                                ct.recipe.clone(),
                                k_recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w));
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_entry(
                                &mut entries,
                                &mut seen,
                                Recipe::sdec(ct.recipe.clone(), k_recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (c) Asymmetric decryption ADec
        for ct in &snapshot {
            if matches!(ct.left, Term::AEnc(_, _)) || matches!(ct.right, Term::AEnc(_, _)) {
                for sk in &snapshot {
                    let pk_l = Term::pk(sk.left.clone()).normalize();
                    let pk_r = Term::pk(sk.right.clone()).normalize();
                    let l_ok = match &ct.left {
                        Term::AEnc(m, pk) if pk.eq_modulo(&pk_l) => Some((**m).clone()),
                        _ => None,
                    };
                    let r_ok = match &ct.right {
                        Term::AEnc(m, pk) if pk.eq_modulo(&pk_r) => Some((**m).clone()),
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::adec(
                                ct.recipe.clone(),
                                sk.recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w));
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_entry(
                                &mut entries,
                                &mut seen,
                                Recipe::adec(ct.recipe.clone(), sk.recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (d) Signature opening OpenSig + verification VerifySig
        for sig in &snapshot {
            if matches!(sig.left, Term::Sign(_, _)) || matches!(sig.right, Term::Sign(_, _)) {
                for pk_entry in &snapshot {
                    let l_ok = match &sig.left {
                        Term::Sign(m, sk) if Term::pk((**sk).clone()).eq_modulo(&pk_entry.left) => {
                            Some((**m).clone())
                        }
                        _ => None,
                    };
                    let r_ok = match &sig.right {
                        Term::Sign(m, sk)
                            if Term::pk((**sk).clone()).eq_modulo(&pk_entry.right) =>
                        {
                            Some((**m).clone())
                        }
                        _ => None,
                    };
                    match (l_ok, r_ok) {
                        (Some(_), None) | (None, Some(_)) => {
                            let test = RecipeTest::DestructorSuccess(Recipe::open_sig(
                                sig.recipe.clone(),
                                pk_entry.recipe.clone(),
                            ));
                            if let Some(w) =
                                test.verify_on_frames(left_frame, right_frame, max_term_size)
                            {
                                return (entries, Some(w));
                            }
                        }
                        (Some(lm), Some(rm)) => {
                            push_entry(
                                &mut entries,
                                &mut seen,
                                Recipe::open_sig(sig.recipe.clone(), pk_entry.recipe.clone()),
                                lm,
                                rm,
                            );
                        }
                        (None, None) => {}
                    }
                }
            }
        }

        // (e) XOR cancellation closure
        if has_xor {
            let cap = snapshot.len().min(32);
            for i in 0..cap {
                for j in (i + 1)..cap {
                    if entries.len() >= max_terms {
                        break;
                    }
                    let shares_l = xor_shares_summand(&snapshot[i].left, &snapshot[j].left);
                    let shares_r = xor_shares_summand(&snapshot[i].right, &snapshot[j].right);
                    if shares_l || shares_r {
                        let xl =
                            Term::xor(snapshot[i].left.clone(), snapshot[j].left.clone()).normalize();
                        let xr = Term::xor(snapshot[i].right.clone(), snapshot[j].right.clone())
                            .normalize();
                        push_entry(
                            &mut entries,
                            &mut seen,
                            Recipe::xor(snapshot[i].recipe.clone(), snapshot[j].recipe.clone()),
                            xl,
                            xr,
                        );
                    }
                }
            }
        }

        // (f) DH exponentiation closure (when known exponents combine with DH group elements)
        if has_dh {
            let cap = snapshot.len().min(24);
            for base_e in &snapshot[..cap] {
                let is_group_base = matches!(base_e.left, Term::DhExp(_, _))
                    || matches!(base_e.right, Term::DhExp(_, _))
                    || base_e.left == Term::generator()
                    || base_e.right == Term::generator();
                if !is_group_base {
                    continue;
                }
                for exp_e in &snapshot[..cap] {
                    if entries.len() >= max_terms {
                        break;
                    }
                    // Avoid building towers of DH-inside-exponent.
                    if matches!(exp_e.left, Term::DhExp(_, _) | Term::Pair(_, _))
                        || matches!(exp_e.right, Term::DhExp(_, _) | Term::Pair(_, _))
                        || exp_e.left.is_one()
                        || exp_e.left.is_zero()
                    {
                        continue;
                    }
                    if base_e.left.depth() >= 3 || base_e.right.depth() >= 3 {
                        continue;
                    }
                    let dl = Term::dh_exp(base_e.left.clone(), exp_e.left.clone()).normalize();
                    let dr = Term::dh_exp(base_e.right.clone(), exp_e.right.clone()).normalize();
                    // Add if it simplifies (e.g. inv cancellation) OR matches an existing entry on either side!
                    let simplifies = dl.size() < base_e.left.size() + exp_e.left.size()
                        || dr.size() < base_e.right.size() + exp_e.right.size();
                    let matches_existing = snapshot
                        .iter()
                        .any(|s| s.left == dl || s.right == dr);
                    if simplifies || matches_existing {
                        push_entry(
                            &mut entries,
                            &mut seen,
                            Recipe::dh_exp(base_e.recipe.clone(), exp_e.recipe.clone()),
                            dl,
                            dr,
                        );
                    }
                }
            }
        }

        // Check if any newly added entries already witness an equality mismatch.
        if entries.len() > prev_len {
            if let Some(w) = find_equality_mismatch(&entries, left_frame, right_frame, max_term_size)
            {
                return (entries, Some(w));
            }
        } else {
            break;
        }
    }

    (entries, None)
}

fn xor_summands(t: &Term, out: &mut Vec<Term>) {
    match t {
        Term::Xor(a, b) => {
            xor_summands(a, out);
            xor_summands(b, out);
        }
        x if x.is_zero() => {}
        x => out.push(x.clone()),
    }
}

fn xor_shares_summand(a: &Term, b: &Term) -> bool {
    if !matches!(a, Term::Xor(_, _)) && !matches!(b, Term::Xor(_, _)) {
        return false;
    }
    let mut sa = Vec::new();
    let mut sb = Vec::new();
    xor_summands(a, &mut sa);
    xor_summands(b, &mut sb);
    sa.iter().any(|x| sb.contains(x))
}

fn term_contains_xor(t: &Term) -> bool {
    match t {
        Term::Xor(_, _) => true,
        Term::Hash(a) => term_contains_xor(a),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b) => term_contains_xor(a) || term_contains_xor(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_contains_xor),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn term_contains_dh(t: &Term) -> bool {
    match t {
        Term::DhExp(_, _) => true,
        Term::Hash(a) => term_contains_dh(a),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::Xor(a, b) => term_contains_dh(a) || term_contains_dh(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_contains_dh),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn term_contains_fn(t: &Term, fn_name: &str) -> bool {
    match t {
        Term::App(n, args) => n == fn_name || args.iter().any(|a| term_contains_fn(a, fn_name)),
        Term::Hash(a) => term_contains_fn(a, fn_name),
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => term_contains_fn(a, fn_name) || term_contains_fn(b, fn_name),
        Term::Kdf(args) => args.iter().any(|a| term_contains_fn(a, fn_name)),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

/// Try to synthesize a constructor recipe for `target` (on `is_left` side) from `entries`,
/// preferring genuine decomposition/reconstruction over directly returning an existing handle
/// at depth 0 so we detect equalities like `ax_0 == H(v_Alice)`!
fn synthesize_for_term(
    target: &Term,
    is_left: bool,
    entries: &[BiEntry],
    depth: usize,
) -> Option<Recipe> {
    if depth > 5 {
        return None;
    }
    if depth > 0 {
        for e in entries {
            let side = if is_left { &e.left } else { &e.right };
            if side == target {
                return Some(e.recipe.clone());
            }
        }
    }
    match target {
        Term::Pub(s) => {
            // Only synthesize public constants that are actually in the attacker's public set.
            entries.iter().find_map(|e| {
                let side = if is_left { &e.left } else { &e.right };
                if side == &Term::Pub(s.clone()) {
                    Some(e.recipe.clone())
                } else {
                    None
                }
            })
        }
        Term::Fresh(_, _) | Term::Var(_) => None,
        Term::Hash(m) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            Some(Recipe::hash(rm))
        }
        Term::Pair(a, b) => {
            let ra = synthesize_for_term(a, is_left, entries, depth + 1)?;
            let rb = synthesize_for_term(b, is_left, entries, depth + 1)?;
            Some(Recipe::pair(ra, rb))
        }
        Term::SEnc(m, k) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rk = synthesize_for_term(k, is_left, entries, depth + 1)?;
            Some(Recipe::senc(rm, rk))
        }
        Term::AEnc(m, pk) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rpk = synthesize_for_term(pk, is_left, entries, depth + 1)?;
            Some(Recipe::aenc(rm, rpk))
        }
        Term::Sign(m, sk) => {
            let rm = synthesize_for_term(m, is_left, entries, depth + 1)?;
            let rsk = synthesize_for_term(sk, is_left, entries, depth + 1)?;
            Some(Recipe::sign(rm, rsk))
        }
        Term::Kdf(args) => {
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(synthesize_for_term(a, is_left, entries, depth + 1)?);
            }
            Some(Recipe::kdf(rargs))
        }
        Term::DhExp(b, e) => {
            if let (Some(rb), Some(re)) = (
                synthesize_for_term(b, is_left, entries, depth + 1),
                synthesize_for_term(e, is_left, entries, depth + 1),
            ) {
                return Some(Recipe::dh_exp(rb, re));
            }
            // Commutative DH split: `exp(exp(g, a), b)` when `exp(g, b)` and `a` are known!
            if let Term::DhExp(inner_b, inner_e) = b.as_ref() {
                let alt_base = Term::dh_exp((**inner_b).clone(), (**e).clone()).normalize();
                if let (Some(rb), Some(re)) = (
                    synthesize_for_term(&alt_base, is_left, entries, depth + 1),
                    synthesize_for_term(inner_e, is_left, entries, depth + 1),
                ) {
                    return Some(Recipe::dh_exp(rb, re));
                }
            }
            None
        }
        Term::Xor(a, b) => {
            let ra = synthesize_for_term(a, is_left, entries, depth + 1)?;
            let rb = synthesize_for_term(b, is_left, entries, depth + 1)?;
            Some(Recipe::xor(ra, rb))
        }
        Term::App(name, args) => {
            if name == "pk" && args.len() == 1 {
                let rsk = synthesize_for_term(&args[0], is_left, entries, depth + 1)?;
                return Some(Recipe::pk(rsk));
            }
            if name == "pair_e" && args.len() == 2 {
                let ra = synthesize_for_term(&args[0], is_left, entries, depth + 1)?;
                let rb = synthesize_for_term(&args[1], is_left, entries, depth + 1)?;
                return Some(Recipe::pair_e(ra, rb));
            }
            if is_unreduced_destructor(target) {
                return None;
            }
            let mut rargs = Vec::with_capacity(args.len());
            for a in args {
                rargs.push(synthesize_for_term(a, is_left, entries, depth + 1)?);
            }
            Some(Recipe::app(name.clone(), rargs))
        }
    }
}

// ============================================================================
// 4. Stateful Bi-Process Model, Budgets & POR Trace-Equivalence Verifier
// ============================================================================

/// A single sequential action in a bi-process thread.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BiAction {
    /// Sample a fresh secret nonce (same fresh identity on both sides).
    New { var: String },
    /// Sample a fresh secret nonce with distinct names on Left vs Right (e.g. unlinkability).
    NewDiff {
        var: String,
        left_name: String,
        right_name: String,
    },
    /// Deterministic local binding `let var = expr`.
    Let { var: String, expr: BiTerm },
    /// Output `msg` to public network channel `channel` (appends to frame + static check).
    Out { channel: String, msg: BiTerm },
    /// Receive an active attacker-crafted message into `var`, optionally matching `pattern`.
    In {
        channel: String,
        var: String,
        pattern: Option<BiTerm>,
    },
    /// Guard checking `lhs == rhs` (or `lhs != rhs` when `negate == true`).
    /// Divergent truth value between Left and Right is an immediate observational violation.
    Guard {
        lhs: BiTerm,
        rhs: BiTerm,
        negate: bool,
    },
    /// Protocol event marker (recorded in traces; commutes under POR).
    Event { label: String, args: Vec<BiTerm> },
    /// Conditional branch: diverges observationally if Left and Right take different branches
    /// with distinct observable effects.
    IfElse {
        lhs: BiTerm,
        rhs: BiTerm,
        then_branch: Vec<BiAction>,
        else_branch: Vec<BiAction>,
    },
}

/// A concurrent protocol role/session thread inside a `BiProcess`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BiThread {
    pub id: String,
    pub actions: Vec<BiAction>,
}

impl BiThread {
    pub fn new(id: impl Into<String>, actions: Vec<BiAction>) -> Self {
        Self {
            id: id.into(),
            actions,
        }
    }
}

/// A complete `diff[left, right]` bi-process specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BiProcess {
    pub name: String,
    pub public_names: Vec<String>,
    pub initial_frame: Vec<BiTerm>,
    pub threads: Vec<BiThread>,
    pub enable_pairings: bool,
}

impl BiProcess {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            public_names: Vec::new(),
            initial_frame: Vec::new(),
            threads: Vec::new(),
            enable_pairings: false,
        }
    }

    pub fn with_public_names(mut self, names: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.public_names = names.into_iter().map(Into::into).collect();
        self
    }

    pub fn with_initial_frame(mut self, frame: Vec<BiTerm>) -> Self {
        self.initial_frame = frame;
        self
    }

    pub fn with_threads(mut self, threads: Vec<BiThread>) -> Self {
        self.threads = threads;
        self
    }

    pub fn with_pairings(mut self, enable: bool) -> Self {
        self.enable_pairings = enable;
        self
    }
}

/// Explicit deterministic safety and performance budgets for trace-equivalence search.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivBudget {
    /// Maximum search-tree states expanded before returning `Inconclusive`.
    pub max_nodes: usize,
    /// Maximum trace depth (number of thread actions executed).
    pub max_depth: usize,
    /// Approximate memory ceiling in megabytes before returning `Inconclusive`.
    pub max_mem_mb: usize,
    /// Wall-clock timeout in milliseconds (enforced on native targets).
    pub timeout_ms: u64,
    /// Maximum number of candidate attacker recipes explored per `In` step.
    pub max_recipes_per_input: usize,
    /// Maximum AST node count of any symbolic term (guards cyclic/exponential terms).
    pub max_term_size: usize,
    /// Maximum derived terms kept in a single static-equivalence closure.
    pub max_static_terms: usize,
    /// Enable sound DeepSec-style Partial-Order Reduction (negative/positive phase compression).
    pub use_por: bool,
}

impl Default for EquivBudget {
    fn default() -> Self {
        Self {
            max_nodes: 5_000,
            max_depth: 48,
            max_mem_mb: 64,
            timeout_ms: 5_000,
            max_recipes_per_input: 24,
            max_term_size: 256,
            max_static_terms: 192,
            use_por: true,
        }
    }
}

/// A single recorded step in a distinguishing attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    pub thread_id: String,
    pub action_kind: String,
    pub detail: String,
    pub input_recipe: Option<Recipe>,
}

/// Classification of how the attacker distinguishes `left` from `right`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DistinguishKind {
    /// Static equivalence failure on the output bi-frame (concrete recipe test).
    StaticEquivalence(StaticDiffWitness),
    /// A protocol `Guard` or `IfElse` evaluated differently on Left vs Right.
    BranchDivergence {
        thread_id: String,
        reason: String,
        left_passed: bool,
        right_passed: bool,
    },
    /// An `In` pattern matched the attacker's recipe on one side and failed on the other.
    InputPatternDivergence {
        thread_id: String,
        recipe: Recipe,
        left_matched: bool,
        right_matched: bool,
    },
}

/// Complete, concretely re-executed distinguishing attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DistinguishingTrace {
    pub protocol_name: String,
    pub steps: Vec<TraceStep>,
    pub kind: DistinguishKind,
    pub left_frame: Vec<Term>,
    pub right_frame: Vec<Term>,
    pub nodes_explored: usize,
    pub reexecuted_verified: bool,
    pub summary: String,
}

/// Final verdict of the observational / trace-equivalence verifier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EquivVerdict {
    Equivalent {
        nodes_explored: usize,
        max_depth_reached: usize,
        states_pruned_por: usize,
        static_checks: usize,
    },
    Distinguished(DistinguishingTrace),
    Inconclusive {
        reason: String,
        nodes_explored: usize,
    },
}

#[derive(Debug, Clone)]
struct ThreadState {
    id: String,
    remaining: Vec<BiAction>,
    left_env: Subst,
    right_env: Subst,
    blocked: bool,
}

#[derive(Debug, Clone)]
struct SearchState {
    threads: Vec<ThreadState>,
    left_frame: Vec<Term>,
    right_frame: Vec<Term>,
    next_fresh_id: u32,
    depth: usize,
    trace: Vec<TraceStep>,
}

impl SearchState {
    fn canonical_key(&self) -> (Vec<(Vec<BiAction>, bool, Subst, Subst)>, Vec<Term>, Vec<Term>) {
        let ts = self
            .threads
            .iter()
            .map(|t| {
                (
                    t.remaining.clone(),
                    t.blocked,
                    t.left_env.clone(),
                    t.right_env.clone(),
                )
            })
            .collect();
        (ts, self.left_frame.clone(), self.right_frame.clone())
    }

    fn approx_bytes(&self) -> usize {
        let frame_bytes: usize = self
            .left_frame
            .iter()
            .chain(self.right_frame.iter())
            .map(|t| t.size() * 32)
            .sum();
        let thread_bytes: usize = self
            .threads
            .iter()
            .map(|t| {
                64 + t.remaining.len() * 48
                    + (t.left_env.len() + t.right_env.len()) * 64
            })
            .sum();
        128 + frame_bytes + thread_bytes + self.trace.len() * 80
    }
}

struct WallClock {
    #[cfg(not(target_arch = "wasm32"))]
    start: std::time::Instant,
    #[cfg(target_arch = "wasm32")]
    _dummy: (),
}

impl WallClock {
    fn now() -> Self {
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            start: std::time::Instant::now(),
            #[cfg(target_arch = "wasm32")]
            _dummy: (),
        }
    }

    fn elapsed_ms(&self) -> u64 {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.start.elapsed().as_millis() as u64
        }
        #[cfg(target_arch = "wasm32")]
        {
            0
        }
    }
}

enum StepOutcome {
    NextStates(Vec<SearchState>),
    Distinguished(DistinguishingTrace),
    BudgetExceeded(String),
}

/// Verify observational / trace equivalence of a `BiProcess` under `budget`.
pub fn verify_trace_equivalence(proc: &BiProcess, budget: &EquivBudget) -> EquivVerdict {
    let clock = WallClock::now();

    // Validate initial frame term sizes up front.
    let mut init_left = Vec::with_capacity(proc.initial_frame.len());
    let mut init_right = Vec::with_capacity(proc.initial_frame.len());
    for bt in &proc.initial_frame {
        let n = bt.normalize();
        if n.left.size() > budget.max_term_size || n.right.size() > budget.max_term_size {
            return EquivVerdict::Inconclusive {
                reason: "initial frame term exceeds max_term_size".to_string(),
                nodes_explored: 0,
            };
        }
        init_left.push(n.left);
        init_right.push(n.right);
    }

    // Immediate static-equivalence check on initial frame.
    let mut static_checks = 1usize;
    if let StaticEquivResult::Distinguished(w) = check_static_equivalence(
        &init_left,
        &init_right,
        &proc.public_names,
        proc.enable_pairings,
        budget.max_static_terms,
        budget.max_term_size,
    ) {
        let mut trace = DistinguishingTrace {
            protocol_name: proc.name.clone(),
            steps: Vec::new(),
            kind: DistinguishKind::StaticEquivalence(w.clone()),
            left_frame: init_left,
            right_frame: init_right,
            nodes_explored: 1,
            reexecuted_verified: false,
            summary: format!(
                "[{}] Initial frame distinguished: {}",
                proc.name, w.explanation
            ),
        };
        trace.reexecuted_verified = reexecute_distinguishing_trace(proc, &trace, budget);
        return EquivVerdict::Distinguished(trace);
    }

    let init_state = SearchState {
        threads: proc
            .threads
            .iter()
            .map(|t| ThreadState {
                id: t.id.clone(),
                remaining: t.actions.clone(),
                left_env: BTreeMap::new(),
                right_env: BTreeMap::new(),
                blocked: false,
            })
            .collect(),
        left_frame: init_left,
        right_frame: init_right,
        next_fresh_id: 1,
        depth: 0,
        trace: Vec::new(),
    };

    let mut frontier: Vec<SearchState> = vec![init_state];
    let mut visited: BTreeSet<(Vec<(Vec<BiAction>, bool, Subst, Subst)>, Vec<Term>, Vec<Term>)> =
        BTreeSet::new();
    let mut nodes_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut states_pruned_por = 0usize;
    let mut approx_mem_bytes = 0usize;
    let max_mem_bytes = budget.max_mem_mb.max(1).saturating_mul(1024 * 1024);

    while !frontier.is_empty() {
        if budget.timeout_ms > 0 && clock.elapsed_ms() >= budget.timeout_ms {
            return EquivVerdict::Inconclusive {
                reason: format!("timeout_ms budget ({} ms) reached", budget.timeout_ms),
                nodes_explored,
            };
        }
        if approx_mem_bytes >= max_mem_bytes {
            return EquivVerdict::Inconclusive {
                reason: format!("max_mem_mb budget ({} MB) reached", budget.max_mem_mb),
                nodes_explored,
            };
        }

        // Deduplicate & respect max_nodes before expanding this BFS level.
        let mut batch: Vec<SearchState> = Vec::new();
        for st in frontier.drain(..) {
            let key = st.canonical_key();
            if !visited.insert(key) {
                continue;
            }
            if nodes_explored >= budget.max_nodes {
                return EquivVerdict::Inconclusive {
                    reason: format!("max_nodes budget ({}) reached", budget.max_nodes),
                    nodes_explored,
                };
            }
            nodes_explored += 1;
            max_depth_reached = max_depth_reached.max(st.depth);
            approx_mem_bytes = approx_mem_bytes.saturating_add(st.approx_bytes());
            batch.push(st);
        }
        if batch.is_empty() {
            break;
        }

        // Expand frontier batch (in parallel on native targets when batch has >= 2 states).
        #[cfg(all(feature = "parallel", not(target_arch = "wasm32")))]
        let outcomes: Vec<(StepOutcome, usize, usize)> = if batch.len() >= 2 {
            batch
                .into_par_iter()
                .map(|st| expand_state(proc, st, budget))
                .collect()
        } else {
            batch
                .into_iter()
                .map(|st| expand_state(proc, st, budget))
                .collect()
        };

        #[cfg(not(all(feature = "parallel", not(target_arch = "wasm32"))))]
        let outcomes: Vec<(StepOutcome, usize, usize)> = batch
            .into_iter()
            .map(|st| expand_state(proc, st, budget))
            .collect();

        for (outcome, por_saved, checks_run) in outcomes {
            states_pruned_por += por_saved;
            static_checks += checks_run;
            match outcome {
                StepOutcome::Distinguished(mut trace) => {
                    trace.nodes_explored = nodes_explored;
                    trace.reexecuted_verified =
                        reexecute_distinguishing_trace(proc, &trace, budget);
                    return EquivVerdict::Distinguished(trace);
                }
                StepOutcome::BudgetExceeded(reason) => {
                    return EquivVerdict::Inconclusive {
                        reason,
                        nodes_explored,
                    };
                }
                StepOutcome::NextStates(nexts) => {
                    frontier.extend(nexts);
                }
            }
        }
    }

    EquivVerdict::Equivalent {
        nodes_explored,
        max_depth_reached,
        states_pruned_por,
        static_checks,
    }
}

fn is_negative_phase_action(action: &BiAction) -> bool {
    !matches!(action, BiAction::In { .. })
}

/// Expand a single search state according to POR (or full interleaving when `use_por == false`).
fn expand_state(
    proc: &BiProcess,
    state: SearchState,
    budget: &EquivBudget,
) -> (StepOutcome, usize, usize) {
    let active_indices: Vec<usize> = state
        .threads
        .iter()
        .enumerate()
        .filter(|(_, t)| !t.blocked && !t.remaining.is_empty())
        .map(|(i, _)| i)
        .collect();

    if active_indices.is_empty() {
        return (StepOutcome::NextStates(Vec::new()), 0, 0);
    }
    if state.depth >= budget.max_depth {
        return (
            StepOutcome::BudgetExceeded(format!("max_depth budget ({}) reached", budget.max_depth)),
            0,
            0,
        );
    }

    // DeepSec Negative/Positive Phase POR:
    // If ANY active thread's next action is a negative-phase (non-input) action
    // (`New`, `NewDiff`, `Let`, `Guard`, `Event`, `Out`, `IfElse`), commit deterministically
    // to the lowest-index such thread (singleton ample set).
    let (chosen_threads, por_pruned) = if budget.use_por {
        if let Some(&neg_idx) = active_indices
            .iter()
            .find(|&&i| is_negative_phase_action(&state.threads[i].remaining[0]))
        {
            (vec![neg_idx], active_indices.len().saturating_sub(1))
        } else {
            (active_indices, 0)
        }
    } else {
        (active_indices, 0)
    };

    let mut next_states = Vec::new();
    let mut static_checks = 0usize;

    for tidx in chosen_threads {
        let action = state.threads[tidx].remaining[0].clone();
        let thread_id = state.threads[tidx].id.clone();

        match action {
            BiAction::New { var } => {
                let mut ns = state.clone();
                let fid = ns.next_fresh_id;
                ns.next_fresh_id += 1;
                let fresh = Term::fresh(format!("{thread_id}_{var}"), fid);
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx].left_env.insert(var.clone(), fresh.clone());
                ns.threads[tidx].right_env.insert(var.clone(), fresh);
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "New".to_string(),
                    detail: format!("new {var}#{fid}"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::NewDiff {
                var,
                left_name,
                right_name,
            } => {
                let mut ns = state.clone();
                let fid = ns.next_fresh_id;
                ns.next_fresh_id += 1;
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx]
                    .left_env
                    .insert(var.clone(), Term::fresh(left_name.clone(), fid));
                ns.threads[tidx]
                    .right_env
                    .insert(var.clone(), Term::fresh(right_name.clone(), fid));
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "NewDiff".to_string(),
                    detail: format!("new {var} = diff[~{left_name}#{fid}, ~{right_name}#{fid}]"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Let { var, expr } => {
                let evaluated = match expr.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                // Check asymmetric destructor failure inside `let`:
                let l_fail = is_unreduced_destructor(&evaluated.left);
                let r_fail = is_unreduced_destructor(&evaluated.right);
                if l_fail != r_fail {
                    let mut trace_steps = state.trace.clone();
                    trace_steps.push(TraceStep {
                        thread_id: thread_id.clone(),
                        action_kind: "Let".to_string(),
                        detail: format!("let {var} destructor divergence"),
                        input_recipe: None,
                    });
                    return (
                        StepOutcome::Distinguished(DistinguishingTrace {
                            protocol_name: proc.name.clone(),
                            steps: trace_steps,
                            kind: DistinguishKind::BranchDivergence {
                                thread_id: thread_id.clone(),
                                reason: format!(
                                    "let `{var}` reduced on one side only (L={}, R={})",
                                    evaluated.left, evaluated.right
                                ),
                                left_passed: !l_fail,
                                right_passed: !r_fail,
                            },
                            left_frame: state.left_frame,
                            right_frame: state.right_frame,
                            nodes_explored: 0,
                            reexecuted_verified: false,
                            summary: format!(
                                "[{}] Thread `{thread_id}` diverged in `let {var}`",
                                proc.name
                            ),
                        }),
                        por_pruned,
                        static_checks,
                    );
                }
                if l_fail && r_fail {
                    // Both sides fail destructor -> thread blocks cleanly.
                    let mut ns = state.clone();
                    ns.threads[tidx].blocked = true;
                    ns.depth += 1;
                    next_states.push(ns);
                    continue;
                }
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                ns.threads[tidx]
                    .left_env
                    .insert(var.clone(), evaluated.left.clone());
                ns.threads[tidx]
                    .right_env
                    .insert(var.clone(), evaluated.right.clone());
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Let".to_string(),
                    detail: format!("let {var} = diff[{}, {}]", evaluated.left, evaluated.right),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Out { channel, msg } => {
                let evaluated = match msg.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                let handle_idx = ns.left_frame.len();
                ns.left_frame.push(evaluated.left.clone());
                ns.right_frame.push(evaluated.right.clone());
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Out".to_string(),
                    detail: format!(
                        "out({channel}, ax_{handle_idx} := diff[{}, {}])",
                        evaluated.left, evaluated.right
                    ),
                    input_recipe: None,
                });

                static_checks += 1;
                if let StaticEquivResult::Distinguished(w) = check_static_equivalence(
                    &ns.left_frame,
                    &ns.right_frame,
                    &proc.public_names,
                    proc.enable_pairings,
                    budget.max_static_terms,
                    budget.max_term_size,
                ) {
                    return (
                        StepOutcome::Distinguished(DistinguishingTrace {
                            protocol_name: proc.name.clone(),
                            steps: ns.trace,
                            kind: DistinguishKind::StaticEquivalence(w.clone()),
                            left_frame: ns.left_frame,
                            right_frame: ns.right_frame,
                            nodes_explored: 0,
                            reexecuted_verified: false,
                            summary: format!(
                                "[{}] Static equivalence broken after `ax_{handle_idx}`: {}",
                                proc.name, w.explanation
                            ),
                        }),
                        por_pruned,
                        static_checks,
                    );
                }
                next_states.push(ns);
            }
            BiAction::Guard { lhs, rhs, negate } => {
                let l_eval = match lhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let r_eval = match rhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let mut pass_l = l_eval.left.eq_modulo(&r_eval.left);
                let mut pass_r = l_eval.right.eq_modulo(&r_eval.right);
                if negate {
                    pass_l = !pass_l;
                    pass_r = !pass_r;
                }
                if pass_l != pass_r {
                    let mut trace_steps = state.trace.clone();
                    trace_steps.push(TraceStep {
                        thread_id: thread_id.clone(),
                        action_kind: "Guard".to_string(),
                        detail: format!(
                            "guard diverged: L({} {} {})={}, R({} {} {})={}",
                            l_eval.left,
                            if negate { "!=" } else { "==" },
                            r_eval.left,
                            pass_l,
                            l_eval.right,
                            if negate { "!=" } else { "==" },
                            r_eval.right,
                            pass_r
                        ),
                        input_recipe: None,
                    });
                    return (
                        StepOutcome::Distinguished(DistinguishingTrace {
                            protocol_name: proc.name.clone(),
                            steps: trace_steps,
                            kind: DistinguishKind::BranchDivergence {
                                thread_id: thread_id.clone(),
                                reason: format!(
                                    "Guard evaluated to `{pass_l}` on Left vs `{pass_r}` on Right"
                                ),
                                left_passed: pass_l,
                                right_passed: pass_r,
                            },
                            left_frame: state.left_frame,
                            right_frame: state.right_frame,
                            nodes_explored: 0,
                            reexecuted_verified: false,
                            summary: format!(
                                "[{}] Thread `{thread_id}` guard diverged (L={pass_l}, R={pass_r})",
                                proc.name
                            ),
                        }),
                        por_pruned,
                        static_checks,
                    );
                }
                let mut ns = state.clone();
                if pass_l {
                    ns.threads[tidx].remaining.remove(0);
                } else {
                    ns.threads[tidx].blocked = true;
                }
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Guard".to_string(),
                    detail: format!("guard={pass_l}"),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::Event { label, args } => {
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                ns.depth += 1;
                ns.trace.push(TraceStep {
                    thread_id,
                    action_kind: "Event".to_string(),
                    detail: format!("event {label}({} args)", args.len()),
                    input_recipe: None,
                });
                next_states.push(ns);
            }
            BiAction::IfElse {
                lhs,
                rhs,
                then_branch,
                else_branch,
            } => {
                let l_eval = match lhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let r_eval = match rhs.apply_envs(
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    budget.max_term_size,
                ) {
                    Ok(v) => v,
                    Err(e) => return (StepOutcome::BudgetExceeded(e), por_pruned, static_checks),
                };
                let cond_l = l_eval.left.eq_modulo(&r_eval.left);
                let cond_r = l_eval.right.eq_modulo(&r_eval.right);
                let mut ns = state.clone();
                ns.threads[tidx].remaining.remove(0);
                let tail = ns.threads[tidx].remaining.clone();
                if cond_l != cond_r {
                    let chosen_l = if cond_l { &then_branch } else { &else_branch };
                    let chosen_r = if cond_r { &then_branch } else { &else_branch };
                    if let Some(zipped) = try_zip_divergent_branches(chosen_l, chosen_r) {
                        ns.threads[tidx].remaining = zipped;
                        ns.threads[tidx].remaining.extend(tail);
                        ns.depth += 1;
                        ns.trace.push(TraceStep {
                            thread_id,
                            action_kind: "IfElse".to_string(),
                            detail: format!(
                                "branch=zipped(L={}, R={})",
                                if cond_l { "then" } else { "else" },
                                if cond_r { "then" } else { "else" }
                            ),
                            input_recipe: None,
                        });
                        next_states.push(ns);
                    } else {
                        let mut trace_steps = state.trace.clone();
                        trace_steps.push(TraceStep {
                            thread_id: thread_id.clone(),
                            action_kind: "IfElse".to_string(),
                            detail: format!("branch diverged: L={cond_l}, R={cond_r}"),
                            input_recipe: None,
                        });
                        return (
                            StepOutcome::Distinguished(DistinguishingTrace {
                                protocol_name: proc.name.clone(),
                                steps: trace_steps,
                                kind: DistinguishKind::BranchDivergence {
                                    thread_id: thread_id.clone(),
                                    reason: format!(
                                        "IfElse condition was `{cond_l}` on Left vs `{cond_r}` on Right"
                                    ),
                                    left_passed: cond_l,
                                    right_passed: cond_r,
                                },
                                left_frame: state.left_frame,
                                right_frame: state.right_frame,
                                nodes_explored: 0,
                                reexecuted_verified: false,
                                summary: format!(
                                    "[{}] Thread `{thread_id}` IfElse diverged (L={cond_l}, R={cond_r})",
                                    proc.name
                                ),
                            }),
                            por_pruned,
                            static_checks,
                        );
                    }
                } else {
                    let chosen = if cond_l { then_branch } else { else_branch };
                    ns.threads[tidx].remaining = chosen;
                    ns.threads[tidx].remaining.extend(tail);
                    ns.depth += 1;
                    ns.trace.push(TraceStep {
                        thread_id,
                        action_kind: "IfElse".to_string(),
                        detail: format!("branch={}", if cond_l { "then" } else { "else" }),
                        input_recipe: None,
                    });
                    next_states.push(ns);
                }
            }
            BiAction::In {
                channel,
                var,
                pattern,
            } => {
                let recipes = generate_attacker_input_recipes(
                    &state.left_frame,
                    &state.right_frame,
                    &proc.public_names,
                    proc.enable_pairings,
                    pattern.as_ref(),
                    &state.threads[tidx].left_env,
                    &state.threads[tidx].right_env,
                    state.depth,
                    budget,
                );

                for recipe in recipes {
                    let val_l = recipe.eval(&state.left_frame, budget.max_term_size);
                    let val_r = recipe.eval(&state.right_frame, budget.max_term_size);
                    let (term_l, term_r) = match (val_l, val_r) {
                        (Ok(tl), Ok(tr)) => (tl, tr),
                        (Ok(_), Err(_)) | (Err(_), Ok(_)) => {
                            let test = RecipeTest::DestructorSuccess(recipe.clone());
                            if let Some(w) = test.verify_on_frames(
                                &state.left_frame,
                                &state.right_frame,
                                budget.max_term_size,
                            ) {
                                return (
                                    StepOutcome::Distinguished(DistinguishingTrace {
                                        protocol_name: proc.name.clone(),
                                        steps: state.trace,
                                        kind: DistinguishKind::StaticEquivalence(w.clone()),
                                        left_frame: state.left_frame,
                                        right_frame: state.right_frame,
                                        nodes_explored: 0,
                                        reexecuted_verified: false,
                                        summary: format!(
                                            "[{}] Input recipe `{recipe}` succeeded on one side only",
                                            proc.name
                                        ),
                                    }),
                                    por_pruned,
                                    static_checks,
                                );
                            }
                            continue;
                        }
                        (Err(_), Err(_)) => continue,
                    };

                    if let Some(pat) = &pattern {
                        let pat_l = apply_subst(&pat.left, &state.threads[tidx].left_env);
                        let pat_r = apply_subst(&pat.right, &state.threads[tidx].right_env);
                        let match_l = match_pattern_eq(&pat_l, &term_l);
                        let match_r = match_pattern_eq(&pat_r, &term_r);
                        let lm = match_l.is_some();
                        let rm = match_r.is_some();
                        match (match_l, match_r) {
                            (Some(_), None) | (None, Some(_)) => {
                                let mut trace_steps = state.trace.clone();
                                trace_steps.push(TraceStep {
                                    thread_id: thread_id.clone(),
                                    action_kind: "In".to_string(),
                                    detail: format!(
                                        "in({channel}, {var} := {recipe}) pattern diverged"
                                    ),
                                    input_recipe: Some(recipe.clone()),
                                });
                                return (
                                    StepOutcome::Distinguished(DistinguishingTrace {
                                        protocol_name: proc.name.clone(),
                                        steps: trace_steps,
                                        kind: DistinguishKind::InputPatternDivergence {
                                            thread_id: thread_id.clone(),
                                            recipe: recipe.clone(),
                                            left_matched: lm,
                                            right_matched: rm,
                                        },
                                        left_frame: state.left_frame,
                                        right_frame: state.right_frame,
                                        nodes_explored: 0,
                                        reexecuted_verified: false,
                                        summary: format!(
                                            "[{}] Thread `{thread_id}` input pattern diverged on \
                                             recipe `{recipe}` (L={lm}, R={rm})",
                                            proc.name
                                        ),
                                    }),
                                    por_pruned,
                                    static_checks,
                                );
                            }
                            (Some(bind_l), Some(bind_r)) => {
                                let mut ns = state.clone();
                                ns.threads[tidx].remaining.remove(0);
                                ns.threads[tidx].left_env =
                                    compose_subst(&ns.threads[tidx].left_env, &bind_l);
                                ns.threads[tidx].right_env =
                                    compose_subst(&ns.threads[tidx].right_env, &bind_r);
                                ns.threads[tidx].left_env.insert(var.clone(), term_l);
                                ns.threads[tidx].right_env.insert(var.clone(), term_r);
                                ns.depth += 1;
                                ns.trace.push(TraceStep {
                                    thread_id: thread_id.clone(),
                                    action_kind: "In".to_string(),
                                    detail: format!("in({channel}, {var} := {recipe})"),
                                    input_recipe: Some(recipe),
                                });
                                next_states.push(ns);
                            }
                            (None, None) => {}
                        }
                    } else {
                        let mut ns = state.clone();
                        ns.threads[tidx].remaining.remove(0);
                        ns.threads[tidx].left_env.insert(var.clone(), term_l);
                        ns.threads[tidx].right_env.insert(var.clone(), term_r);
                        ns.depth += 1;
                        ns.trace.push(TraceStep {
                            thread_id: thread_id.clone(),
                            action_kind: "In".to_string(),
                            detail: format!("in({channel}, {var} := {recipe})"),
                            input_recipe: Some(recipe),
                        });
                        next_states.push(ns);
                    }
                }
            }
        }
    }

    (StepOutcome::NextStates(next_states), por_pruned, static_checks)
}

/// Equational one-way pattern matching: binds variables in `pattern` so it equals `concrete`.
fn match_pattern_eq(pattern: &Term, concrete: &Term) -> Option<Subst> {
    let pnorm = pattern.normalize();
    let cnorm = concrete.normalize();
    for s in unify_equational(&pnorm, &cnorm) {
        let applied = apply_subst(&pnorm, &s);
        if applied.eq_modulo(&cnorm) {
            return Some(s);
        }
    }
    None
}

/// Generate a bounded, prioritized set of active attacker recipes for an `In` step:
/// 1. Pattern-guided synthesized recipes (if `pattern` is present),
/// 2. All derived recipes in the current bi-frame closure (handles, plaintexts, projections, publics),
/// 3. A fresh attacker nonce `adv_<depth>`.
#[allow(clippy::too_many_arguments)]
fn generate_attacker_input_recipes(
    left_frame: &[Term],
    right_frame: &[Term],
    public_names: &[String],
    enable_pairings: bool,
    pattern: Option<&BiTerm>,
    left_env: &Subst,
    right_env: &Subst,
    depth: usize,
    budget: &EquivBudget,
) -> Vec<Recipe> {
    let (entries, _) = compute_biframe_closure(
        left_frame,
        right_frame,
        public_names,
        enable_pairings,
        budget.max_static_terms,
        budget.max_term_size,
    );

    let mut out = Vec::new();
    let mut seen: BTreeSet<Recipe> = BTreeSet::new();
    let mut push = |r: Recipe| {
        if out.len() < budget.max_recipes_per_input && seen.insert(r.clone()) {
            out.push(r);
        }
    };

    // 1. Frame handles first (enables immediate replay / reflection / forwarding attacks!).
    for i in 0..left_frame.len() {
        push(Recipe::Handle(i));
    }

    // 2. Pattern-guided synthesis if a pattern is given.
    if let Some(pat) = pattern {
        let pat_l = apply_subst(&pat.left, left_env);
        let pat_r = apply_subst(&pat.right, right_env);
        let mut pat_cands = Vec::new();
        pat_cands.extend(synthesize_recipes_for_pattern(&pat_l, true, &entries, depth, 0));
        pat_cands.extend(synthesize_recipes_for_pattern(&pat_r, false, &entries, depth, 0));
        // Keep synthesized recipes that match at least one side (or trigger destructor asymmetry)
        // first so budget slots are never wasted on non-matching constants.
        for r in pat_cands {
            let ok_l = r
                .eval(left_frame, budget.max_term_size)
                .ok()
                .is_some_and(|t| match_pattern_eq(&pat_l, &t).is_some());
            let ok_r = r
                .eval(right_frame, budget.max_term_size)
                .ok()
                .is_some_and(|t| match_pattern_eq(&pat_r, &t).is_some());
            if ok_l || ok_r {
                push(r);
            }
        }
    }

    // 3. Fresh attacker nonce.
    push(Recipe::fresh_adv(format!("{depth}")));

    // 4. Derived recipes from deductive closure (prioritizing non-builtin derived terms).
    for e in &entries {
        if !matches!(&e.recipe, Recipe::Pub(s) if matches!(s.as_str(), "zero" | "one" | "g" | "true"))
        {
            push(e.recipe.clone());
        }
    }

    // 5. Simple DH exponentiation by attacker nonce `exp(g, adv)` if DH is present.
    if left_frame.iter().any(term_contains_dh) || right_frame.iter().any(term_contains_dh) {
        push(Recipe::dh_exp(
            Recipe::pub_const("g"),
            Recipe::fresh_adv(format!("dh_{depth}")),
        ));
    }

    out
}

fn synthesize_recipes_for_pattern(
    pat: &Term,
    is_left: bool,
    entries: &[BiEntry],
    depth_id: usize,
    rec_depth: usize,
) -> Vec<Recipe> {
    if rec_depth > 4 {
        return Vec::new();
    }
    let mut out = Vec::new();
    match pat {
        Term::Var(_) => {
            // Prioritize decrypted / projected / fresh secrets before public constants!
            for e in entries {
                let side = if is_left { &e.left } else { &e.right };
                if matches!(side, Term::Fresh(_, _)) {
                    out.push(e.recipe.clone());
                }
            }
            out.push(Recipe::fresh_adv(format!("v_{depth_id}_{rec_depth}")));
            for e in entries {
                if !matches!(&e.recipe, Recipe::Pub(s) if matches!(s.as_str(), "zero" | "one" | "g" | "true"))
                {
                    if out.len() >= 12 {
                        break;
                    }
                    if !out.contains(&e.recipe) {
                        out.push(e.recipe.clone());
                    }
                }
            }
        }
        Term::Pub(_) | Term::Fresh(_, _) => {
            for e in entries {
                let side = if is_left { &e.left } else { &e.right };
                if side == pat {
                    out.push(e.recipe.clone());
                    break;
                }
            }
        }
        Term::Pair(a, b) => {
            let ras = synthesize_recipes_for_pattern(a, is_left, entries, depth_id, rec_depth + 1);
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            for ra in ras.iter().take(6) {
                for rb in rbs.iter().take(6) {
                    out.push(Recipe::pair(ra.clone(), rb.clone()));
                }
            }
        }
        Term::AEnc(m, pk) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rpks =
                synthesize_recipes_for_pattern(pk, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(6) {
                for rpk in rpks.iter().take(3) {
                    out.push(Recipe::aenc(rm.clone(), rpk.clone()));
                }
            }
        }
        Term::SEnc(m, k) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rks = synthesize_recipes_for_pattern(k, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(6) {
                for rk in rks.iter().take(3) {
                    out.push(Recipe::senc(rm.clone(), rk.clone()));
                }
            }
        }
        Term::Hash(m) => {
            for rm in
                synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1)
                    .into_iter()
                    .take(3)
            {
                out.push(Recipe::hash(rm));
            }
        }
        Term::DhExp(b, e) => {
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            let res = synthesize_recipes_for_pattern(e, is_left, entries, depth_id, rec_depth + 1);
            for rb in rbs.iter().take(2) {
                for re in res.iter().take(2) {
                    out.push(Recipe::dh_exp(rb.clone(), re.clone()));
                }
            }
        }
        Term::Sign(m, sk) => {
            let rms = synthesize_recipes_for_pattern(m, is_left, entries, depth_id, rec_depth + 1);
            let rsks =
                synthesize_recipes_for_pattern(sk, is_left, entries, depth_id, rec_depth + 1);
            for rm in rms.iter().take(2) {
                for rsk in rsks.iter().take(2) {
                    out.push(Recipe::sign(rm.clone(), rsk.clone()));
                }
            }
        }
        Term::Xor(a, b) => {
            let ras = synthesize_recipes_for_pattern(a, is_left, entries, depth_id, rec_depth + 1);
            let rbs = synthesize_recipes_for_pattern(b, is_left, entries, depth_id, rec_depth + 1);
            for ra in ras.iter().take(2) {
                for rb in rbs.iter().take(2) {
                    out.push(Recipe::xor(ra.clone(), rb.clone()));
                }
            }
        }
        Term::Kdf(_) | Term::App(_, _) => {
            if let Some(r) = synthesize_for_term(pat, is_left, entries, 1) {
                out.push(r);
            }
        }
    }
    out
}

/// Independently replay a `DistinguishingTrace` from scratch on `proc` and verify that the
/// reported distinguishing condition genuinely holds on concrete frames / branches.
pub fn reexecute_distinguishing_trace(
    proc: &BiProcess,
    trace: &DistinguishingTrace,
    budget: &EquivBudget,
) -> bool {
    let mut threads: Vec<ThreadState> = proc
        .threads
        .iter()
        .map(|t| ThreadState {
            id: t.id.clone(),
            remaining: t.actions.clone(),
            left_env: BTreeMap::new(),
            right_env: BTreeMap::new(),
            blocked: false,
        })
        .collect();
    let mut left_frame: Vec<Term> = proc
        .initial_frame
        .iter()
        .map(|b| b.left.normalize())
        .collect();
    let mut right_frame: Vec<Term> = proc
        .initial_frame
        .iter()
        .map(|b| b.right.normalize())
        .collect();
    let mut next_fresh_id = 1u32;

    let step_count = trace.steps.len();
    for (idx, step) in trace.steps.iter().enumerate() {
        let is_last = idx + 1 == step_count;
        let Some(tidx) = threads.iter().position(|t| t.id == step.thread_id) else {
            return false;
        };
        if threads[tidx].blocked || threads[tidx].remaining.is_empty() {
            return false;
        }
        let action = threads[tidx].remaining[0].clone();
        match action {
            BiAction::New { var } => {
                let fid = next_fresh_id;
                next_fresh_id += 1;
                let fresh = Term::fresh(format!("{}_{var}", step.thread_id), fid);
                threads[tidx].remaining.remove(0);
                threads[tidx].left_env.insert(var.clone(), fresh.clone());
                threads[tidx].right_env.insert(var, fresh);
            }
            BiAction::NewDiff {
                var,
                left_name,
                right_name,
            } => {
                let fid = next_fresh_id;
                next_fresh_id += 1;
                threads[tidx].remaining.remove(0);
                threads[tidx]
                    .left_env
                    .insert(var.clone(), Term::fresh(left_name, fid));
                threads[tidx]
                    .right_env
                    .insert(var, Term::fresh(right_name, fid));
            }
            BiAction::Let { var, expr } => {
                let Ok(ev) = expr.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let lf = is_unreduced_destructor(&ev.left);
                let rf = is_unreduced_destructor(&ev.right);
                if lf != rf {
                    return is_last
                        && matches!(
                            &trace.kind,
                            DistinguishKind::BranchDivergence {
                                left_passed,
                                right_passed,
                                ..
                            } if *left_passed == !lf && *right_passed == !rf
                        );
                }
                threads[tidx].remaining.remove(0);
                threads[tidx].left_env.insert(var.clone(), ev.left);
                threads[tidx].right_env.insert(var, ev.right);
            }
            BiAction::Out { msg, .. } => {
                let Ok(ev) = msg.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                threads[tidx].remaining.remove(0);
                left_frame.push(ev.left);
                right_frame.push(ev.right);
            }
            BiAction::Guard { lhs, rhs, negate } => {
                let Ok(le) = lhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let Ok(re) = rhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let mut pl = le.left.eq_modulo(&re.left);
                let mut pr = le.right.eq_modulo(&re.right);
                if negate {
                    pl = !pl;
                    pr = !pr;
                }
                if pl != pr {
                    return is_last
                        && matches!(
                            &trace.kind,
                            DistinguishKind::BranchDivergence {
                                left_passed,
                                right_passed,
                                ..
                            } if *left_passed == pl && *right_passed == pr
                        );
                }
                if pl {
                    threads[tidx].remaining.remove(0);
                } else {
                    threads[tidx].blocked = true;
                }
            }
            BiAction::Event { .. } => {
                threads[tidx].remaining.remove(0);
            }
            BiAction::IfElse {
                lhs,
                rhs,
                then_branch,
                else_branch,
            } => {
                let Ok(le) = lhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let Ok(re) = rhs.apply_envs(
                    &threads[tidx].left_env,
                    &threads[tidx].right_env,
                    budget.max_term_size,
                ) else {
                    return false;
                };
                let cl = le.left.eq_modulo(&re.left);
                let cr = le.right.eq_modulo(&re.right);
                threads[tidx].remaining.remove(0);
                let tail = threads[tidx].remaining.clone();
                if cl != cr {
                    let chosen_l = if cl { &then_branch } else { &else_branch };
                    let chosen_r = if cr { &then_branch } else { &else_branch };
                    if let Some(zipped) = try_zip_divergent_branches(chosen_l, chosen_r) {
                        threads[tidx].remaining = zipped;
                        threads[tidx].remaining.extend(tail);
                    } else {
                        return is_last
                            && matches!(
                                &trace.kind,
                                DistinguishKind::BranchDivergence {
                                    left_passed,
                                    right_passed,
                                    ..
                                } if *left_passed == cl && *right_passed == cr
                            );
                    }
                } else {
                    let chosen = if cl { then_branch } else { else_branch };
                    threads[tidx].remaining = chosen;
                    threads[tidx].remaining.extend(tail);
                }
            }
            BiAction::In { var, pattern, .. } => {
                let Some(recipe) = &step.input_recipe else {
                    return false;
                };
                let Ok(tl) = recipe.eval(&left_frame, budget.max_term_size) else {
                    return false;
                };
                let Ok(tr) = recipe.eval(&right_frame, budget.max_term_size) else {
                    return false;
                };
                if let Some(pat) = pattern {
                    let pat_l = apply_subst(&pat.left, &threads[tidx].left_env);
                    let pat_r = apply_subst(&pat.right, &threads[tidx].right_env);
                    let ml = match_pattern_eq(&pat_l, &tl);
                    let mr = match_pattern_eq(&pat_r, &tr);
                    let lm = ml.is_some();
                    let rm = mr.is_some();
                    match (ml, mr) {
                        (Some(_), None) | (None, Some(_)) => {
                            return is_last
                                && matches!(
                                    &trace.kind,
                                    DistinguishKind::InputPatternDivergence {
                                        left_matched,
                                        right_matched,
                                        ..
                                    } if *left_matched == lm && *right_matched == rm
                                );
                        }
                        (Some(bl), Some(br)) => {
                            threads[tidx].remaining.remove(0);
                            threads[tidx].left_env = compose_subst(&threads[tidx].left_env, &bl);
                            threads[tidx].right_env = compose_subst(&threads[tidx].right_env, &br);
                            threads[tidx].left_env.insert(var.clone(), tl);
                            threads[tidx].right_env.insert(var, tr);
                        }
                        (None, None) => return false,
                    }
                } else {
                    threads[tidx].remaining.remove(0);
                    threads[tidx].left_env.insert(var.clone(), tl);
                    threads[tidx].right_env.insert(var, tr);
                }
            }
        }
    }

    match &trace.kind {
        DistinguishKind::StaticEquivalence(w) => w
            .test
            .verify_on_frames(&left_frame, &right_frame, budget.max_term_size)
            .is_some(),
        _ => false,
    }
}

// ============================================================================
// 5. CCSA Shared `.oven` Protocol IR Lowering
// ============================================================================

/// Structurally zip two divergent `IfElse` branches into a single unified bi-action
/// continuation so observationally identical (or statically comparable) branches are
/// verified instead of triggering a spurious `BranchDivergence`.
fn try_zip_divergent_branches(
    left: &[BiAction],
    right: &[BiAction],
) -> Option<Vec<BiAction>> {
    if left.len() != right.len() {
        return None;
    }
    let mut out = Vec::with_capacity(left.len());
    for (la, ra) in left.iter().zip(right.iter()) {
        if la == ra {
            out.push(la.clone());
            continue;
        }
        match (la, ra) {
            (
                BiAction::Out {
                    channel: cl,
                    msg: ml,
                },
                BiAction::Out {
                    channel: cr,
                    msg: mr,
                },
            ) if cl == cr => out.push(BiAction::Out {
                channel: cl.clone(),
                msg: BiTerm::diff(ml.left.clone(), mr.right.clone()),
            }),
            (
                BiAction::Let { var: vl, expr: el },
                BiAction::Let { var: vr, expr: er },
            ) if vl == vr => out.push(BiAction::Let {
                var: vl.clone(),
                expr: BiTerm::diff(el.left.clone(), er.right.clone()),
            }),
            (BiAction::New { var: vl }, BiAction::New { var: vr }) if vl == vr => {
                out.push(BiAction::New { var: vl.clone() })
            }
            (
                BiAction::NewDiff {
                    var: vl,
                    left_name,
                    ..
                },
                BiAction::NewDiff {
                    var: vr,
                    right_name,
                    ..
                },
            ) if vl == vr => out.push(BiAction::NewDiff {
                var: vl.clone(),
                left_name: left_name.clone(),
                right_name: right_name.clone(),
            }),
            (
                BiAction::Event {
                    label: ll,
                    args: al,
                },
                BiAction::Event {
                    label: lr,
                    args: ar,
                },
            ) if ll == lr && al.len() == ar.len() => out.push(BiAction::Event {
                label: ll.clone(),
                args: al
                    .iter()
                    .zip(ar.iter())
                    .map(|(a, b)| BiTerm::diff(a.left.clone(), b.right.clone()))
                    .collect(),
            }),
            (
                BiAction::Guard {
                    lhs: l1,
                    rhs: r1,
                    negate: n1,
                },
                BiAction::Guard {
                    lhs: l2,
                    rhs: r2,
                    negate: n2,
                },
            ) if n1 == n2 => out.push(BiAction::Guard {
                lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
                rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
                negate: *n1,
            }),
            (
                BiAction::IfElse {
                    lhs: l1,
                    rhs: r1,
                    then_branch: t1,
                    else_branch: e1,
                },
                BiAction::IfElse {
                    lhs: l2,
                    rhs: r2,
                    then_branch: t2,
                    else_branch: e2,
                },
            ) => {
                let zt = try_zip_divergent_branches(t1, t2)?;
                let ze = try_zip_divergent_branches(e1, e2)?;
                out.push(BiAction::IfElse {
                    lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
                    rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
                    then_branch: zt,
                    else_branch: ze,
                });
            }
            _ => return None,
        }
    }
    Some(out)
}

/// Unified CCSA bridge model extracted from a single `.oven` `TypedIr`, feeding BOTH
/// symbolic trace-equivalence (`BiProcess`) AND MSR/computational models without divergence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CcsaProtocolModel {
    pub protocol_name: String,
    pub biprocess: BiProcess,
    pub msr_models: Vec<LoweredProtocolModel>,
    pub diff_sites: usize,
    #[serde(default)]
    pub lowering_incomplete: Vec<String>,
}

/// Lower every `TopDecl::Protocol` in a parsed/checked `.oven` `TypedIr` into a
/// `CcsaProtocolModel` (supporting `diff(left, right)` expressions directly inside `.oven`
/// protocol bodies!).
pub fn lower_oven_to_biprocess(ir: &TypedIr) -> Result<Vec<CcsaProtocolModel>, String> {
    let mut decls = Vec::new();
    collect_oven_protocols(&ir.ast.items, &mut decls);
    if decls.is_empty() {
        return Err("no `protocol` declarations found in `.oven` IR".to_string());
    }

    let all_msr = lower_ir_to_msr_models(ir);
    let mut out = Vec::with_capacity(decls.len());

    for decl in decls {
        if let TopDecl::Protocol { name, body, .. } = &decl.node {
            let (bp, diff_sites, lowering_incomplete) =
                lower_single_oven_protocol_to_biprocess(name, body);
            let msr_models: Vec<LoweredProtocolModel> = all_msr
                .iter()
                .filter(|m| m.protocol_name == *name)
                .cloned()
                .collect();
            out.push(CcsaProtocolModel {
                protocol_name: name.clone(),
                biprocess: bp,
                msr_models,
                diff_sites,
                lowering_incomplete,
            });
        }
    }

    Ok(out)
}

/// Lower a pair of `.oven` `TopDecl::Protocol` declarations (`left_name` vs `right_name`, e.g.,
/// real-world vs ideal-world) from the same `.oven` file into a single `CcsaProtocolModel`.
pub fn lower_oven_pair_to_biprocess(
    ir: &TypedIr,
    left_name: &str,
    right_name: &str,
) -> Result<CcsaProtocolModel, String> {
    let mut decls = Vec::new();
    collect_oven_protocols(&ir.ast.items, &mut decls);

    let left_body = decls
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Protocol { name, body, .. } if name == left_name => Some(body),
            _ => None,
        })
        .ok_or_else(|| format!("left protocol `{left_name}` not found in `.oven` IR"))?;

    let right_body = decls
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Protocol { name, body, .. } if name == right_name => Some(body),
            _ => None,
        })
        .ok_or_else(|| format!("right protocol `{right_name}` not found in `.oven` IR"))?;

    let (left_bp, _, left_incomplete) =
        lower_single_oven_protocol_to_biprocess(left_name, left_body);
    let (right_bp, _, right_incomplete) =
        lower_single_oven_protocol_to_biprocess(right_name, right_body);
    let mut lowering_incomplete = left_incomplete;
    lowering_incomplete.extend(right_incomplete);

    let combined_name = format!("diff[{left_name}, {right_name}]");
    let mut public_names: BTreeSet<String> = BTreeSet::new();
    public_names.extend(left_bp.public_names.iter().cloned());
    public_names.extend(right_bp.public_names.iter().cloned());

    // Zip initial frames (taking left side of left_bp and right side of right_bp).
    let mut init_frame = Vec::new();
    let max_init = left_bp.initial_frame.len().max(right_bp.initial_frame.len());
    for i in 0..max_init {
        let lt = left_bp
            .initial_frame
            .get(i)
            .map(|b| b.left.clone())
            .unwrap_or_else(|| Term::pub_const("unit"));
        let rt = right_bp
            .initial_frame
            .get(i)
            .map(|b| b.right.clone())
            .unwrap_or_else(|| Term::pub_const("unit"));
        init_frame.push(BiTerm::diff(lt, rt));
    }

    // Align threads by party id (or index fallback) and zip actions into a bi-thread.
    let mut threads = Vec::new();
    let mut diff_sites = 0usize;
    let thread_count = left_bp.threads.len().max(right_bp.threads.len());
    for i in 0..thread_count {
        let lt = left_bp.threads.get(i);
        let rt = right_bp.threads.get(i);
        let tid = lt
            .map(|t| t.id.clone())
            .or_else(|| rt.map(|t| t.id.clone()))
            .unwrap_or_else(|| format!("Role_{i}"));
        let l_acts = lt.map(|t| t.actions.as_slice()).unwrap_or(&[]);
        let r_acts = rt.map(|t| t.actions.as_slice()).unwrap_or(&[]);
        let max_a = l_acts.len().max(r_acts.len());
        let mut zipped = Vec::with_capacity(max_a);
        for j in 0..max_a {
            match (l_acts.get(j), r_acts.get(j)) {
                (Some(la), Some(ra)) => match zip_bi_actions(la, ra, &mut diff_sites) {
                    Ok(za) => zipped.push(za),
                    Err(reason) => {
                        lowering_incomplete.push(format!("thread `{tid}` step {j}: {reason}"));
                    }
                },
                (Some(_), None) => {
                    diff_sites += 1;
                    lowering_incomplete.push(format!(
                        "thread `{tid}` step {j}: left protocol has extra action absent on right"
                    ));
                }
                (None, Some(_)) => {
                    diff_sites += 1;
                    lowering_incomplete.push(format!(
                        "thread `{tid}` step {j}: right protocol has extra action absent on left"
                    ));
                }
                (None, None) => {}
            }
        }
        threads.push(BiThread::new(tid, zipped));
    }

    let all_msr: Vec<LoweredProtocolModel> = lower_ir_to_msr_models(ir)
        .into_iter()
        .filter(|m| m.protocol_name == left_name || m.protocol_name == right_name)
        .collect();

    Ok(CcsaProtocolModel {
        protocol_name: combined_name.clone(),
        biprocess: BiProcess {
            name: combined_name,
            public_names: public_names.into_iter().collect(),
            initial_frame: init_frame,
            threads,
            enable_pairings: left_bp.enable_pairings || right_bp.enable_pairings,
        },
        msr_models: all_msr,
        diff_sites,
        lowering_incomplete,
    })
}

/// Convenience helper: lower every `.oven` protocol in `ir` and run trace-equivalence.
pub fn verify_oven_trace_equiv(
    ir: &TypedIr,
    budget: &EquivBudget,
) -> Result<Vec<(String, EquivVerdict)>, String> {
    let models = lower_oven_to_biprocess(ir)?;
    Ok(models
        .into_iter()
        .map(|m| {
            let v = if !m.lowering_incomplete.is_empty() {
                EquivVerdict::Inconclusive {
                    reason: format!(
                        "incomplete `.oven` lowering: {}",
                        m.lowering_incomplete.join("; ")
                    ),
                    nodes_explored: 0,
                }
            } else {
                verify_trace_equivalence(&m.biprocess, budget)
            };
            (m.protocol_name, v)
        })
        .collect())
}

/// Convenience helper: lower paired `(left_name, right_name)` `.oven` protocols and run
/// observational / trace equivalence.
pub fn verify_oven_pair_trace_equiv(
    ir: &TypedIr,
    left_name: &str,
    right_name: &str,
    budget: &EquivBudget,
) -> Result<EquivVerdict, String> {
    let model = lower_oven_pair_to_biprocess(ir, left_name, right_name)?;
    if !model.lowering_incomplete.is_empty() {
        return Ok(EquivVerdict::Inconclusive {
            reason: format!(
                "incomplete paired `.oven` lowering: {}",
                model.lowering_incomplete.join("; ")
            ),
            nodes_explored: 0,
        });
    }
    Ok(verify_trace_equivalence(&model.biprocess, budget))
}

fn zip_bi_actions(la: &BiAction, ra: &BiAction, diff_sites: &mut usize) -> Result<BiAction, String> {
    if la == ra {
        return Ok(la.clone());
    }
    *diff_sites += 1;
    match (la, ra) {
        (BiAction::New { var: vl }, BiAction::New { var: vr }) => {
            if vl == vr {
                Ok(BiAction::New { var: vl.clone() })
            } else {
                Ok(BiAction::NewDiff {
                    var: vl.clone(),
                    left_name: vl.clone(),
                    right_name: vr.clone(),
                })
            }
        }
        (BiAction::Let { var: vl, expr: el }, BiAction::Let { var: vr, expr: er })
            if vl == vr =>
        {
            Ok(BiAction::Let {
                var: vl.clone(),
                expr: BiTerm::diff(el.left.clone(), er.right.clone()),
            })
        }
        (BiAction::Out { channel: cl, msg: ml }, BiAction::Out { channel: cr, msg: mr })
            if cl == cr =>
        {
            Ok(BiAction::Out {
                channel: cl.clone(),
                msg: BiTerm::diff(ml.left.clone(), mr.right.clone()),
            })
        }
        (
            BiAction::In {
                channel: cl,
                var: vl,
                pattern: pl,
            },
            BiAction::In {
                channel: cr,
                var: vr,
                pattern: pr,
            },
        ) if cl == cr && vl == vr => {
            let pat = match (pl, pr) {
                (Some(a), Some(b)) => Some(BiTerm::diff(a.left.clone(), b.right.clone())),
                (None, None) => None,
                _ => {
                    return Err("mismatched input pattern presence between left and right".to_string());
                }
            };
            Ok(BiAction::In {
                channel: cl.clone(),
                var: vl.clone(),
                pattern: pat,
            })
        }
        (
            BiAction::Guard {
                lhs: l1,
                rhs: r1,
                negate: n1,
            },
            BiAction::Guard {
                lhs: l2,
                rhs: r2,
                negate: n2,
            },
        ) if n1 == n2 => Ok(BiAction::Guard {
            lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
            rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
            negate: *n1,
        }),
        (
            BiAction::Event {
                label: ll,
                args: al,
            },
            BiAction::Event {
                label: lr,
                args: ar,
            },
        ) if ll == lr && al.len() == ar.len() => Ok(BiAction::Event {
            label: ll.clone(),
            args: al
                .iter()
                .zip(ar.iter())
                .map(|(a, b)| BiTerm::diff(a.left.clone(), b.right.clone()))
                .collect(),
        }),
        (
            BiAction::IfElse {
                lhs: l1,
                rhs: r1,
                then_branch: t1,
                else_branch: e1,
            },
            BiAction::IfElse {
                lhs: l2,
                rhs: r2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            let zt = try_zip_divergent_branches(t1, t2)
                .ok_or_else(|| "mismatched IfElse then-branch actions".to_string())?;
            let ze = try_zip_divergent_branches(e1, e2)
                .ok_or_else(|| "mismatched IfElse else-branch actions".to_string())?;
            Ok(BiAction::IfElse {
                lhs: BiTerm::diff(l1.left.clone(), l2.right.clone()),
                rhs: BiTerm::diff(r1.left.clone(), r2.right.clone()),
                then_branch: zt,
                else_branch: ze,
            })
        }
        _ => Err(format!(
            "incompatible action pair between left and right ({la:?} vs {ra:?})"
        )),
    }
}

fn collect_oven_protocols<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => out.push(item),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_oven_protocols(body, out),
            _ => {}
        }
    }
}

#[derive(Default)]
struct OvenLowerCtx {
    parties_order: Vec<String>,
    party_actions: BTreeMap<String, Vec<BiAction>>,
    party_bound: BTreeMap<String, BTreeSet<String>>,
    pending_in: BTreeMap<String, Vec<(String, Vec<String>)>>,
    public_names: BTreeSet<String>,
    enable_pairings: bool,
    diff_sites: usize,
    lowering_incomplete: Vec<String>,
}

const MAX_FOR_UNROLL: usize = 32;

impl OvenLowerCtx {
    fn ensure_party(&mut self, party: &str) {
        if !self.party_actions.contains_key(party) {
            self.parties_order.push(party.to_string());
            self.party_actions.insert(party.to_string(), Vec::new());
            self.party_bound.insert(party.to_string(), BTreeSet::new());
            self.public_names.insert(party.to_string());
        }
    }
}

fn lower_single_oven_protocol_to_biprocess(
    name: &str,
    body: &[Spanned<ProtoStmt>],
) -> (BiProcess, usize, Vec<String>) {
    let mut ctx = OvenLowerCtx::default();
    lower_oven_proto_stmts(body, &mut ctx);

    let threads = ctx
        .parties_order
        .into_iter()
        .map(|p| {
            let acts = ctx.party_actions.remove(&p).unwrap_or_default();
            BiThread::new(p, acts)
        })
        .collect();

    let bp = BiProcess {
        name: name.to_string(),
        public_names: ctx.public_names.into_iter().collect(),
        initial_frame: Vec::new(),
        threads,
        enable_pairings: ctx.enable_pairings,
    };
    (bp, ctx.diff_sites, ctx.lowering_incomplete)
}

fn lower_oven_proto_stmts(stmts: &[Spanned<ProtoStmt>], ctx: &mut OvenLowerCtx) {
    let mut i = 0;
    while i < stmts.len() {
        match &stmts[i].node {
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                lower_oven_proto_stmts(body, ctx);
            }
            ProtoStmt::LoopRound { range, body, .. } => {
                match eval_concrete_for_iter(&range.node) {
                    Ok(items) => {
                        for _ in items {
                            lower_oven_proto_stmts(body, ctx);
                        }
                    }
                    Err(reason) => ctx
                        .lowering_incomplete
                        .push(format!("unsupported LoopRound: {reason}")),
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                ctx.ensure_party(party);
                // Consume any pending incoming messages addressed to `party` before running block.
                if let Some(incoming) = ctx.pending_in.remove(party) {
                    for (from, fields) in incoming {
                        let ch = format!("{from}_to_{party}");
                        if fields.len() == 1 {
                            let v = fields[0].clone();
                            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: v,
                                pattern: None,
                            });
                        } else if fields.len() > 1 {
                            let tuple_var = format!("msg_from_{from}");
                            let pat_vars: Vec<BiTerm> =
                                fields.iter().map(BiTerm::var).collect();
                            for f in &fields {
                                ctx.party_bound.get_mut(party).unwrap().insert(f.clone());
                            }
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: tuple_var,
                                pattern: Some(BiTerm::tuple(pat_vars)),
                            });
                        } else {
                            let v = format!("in_{from}");
                            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: v,
                                pattern: None,
                            });
                        }
                    }
                }
                lower_oven_stmts(party, body, ctx);

                // Look ahead for immediately following SendArrows from `party`.
                while i + 1 < stmts.len() {
                    if let ProtoStmt::SendArrow { from, to, msg } = &stmts[i + 1].node {
                        if from == party {
                            ctx.ensure_party(to);
                            let bt = lower_oven_expr_to_biterm(&msg.node, party, ctx);
                            let ch = format!("{from}_to_{to}");
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::Out {
                                channel: ch,
                                msg: bt,
                            });
                            let fields = oven_expr_field_names(&msg.node);
                            ctx.pending_in
                                .entry(to.clone())
                                .or_default()
                                .push((party.clone(), fields));
                            i += 1;
                            continue;
                        }
                    }
                    break;
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                ctx.ensure_party(from);
                ctx.ensure_party(to);
                let bt = lower_oven_expr_to_biterm(&msg.node, from, ctx);
                let ch = format!("{from}_to_{to}");
                ctx.party_actions.get_mut(from).unwrap().push(BiAction::Out {
                    channel: ch,
                    msg: bt,
                });
                let fields = oven_expr_field_names(&msg.node);
                ctx.pending_in
                    .entry(to.clone())
                    .or_default()
                    .push((from.clone(), fields));
            }
            ProtoStmt::State(_) => {
                ctx.lowering_incomplete
                    .push("unsupported ProtoStmt::State".to_string());
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                ctx.lowering_incomplete
                    .push(format!("unsupported ProtoStmt::OnHandler `{trigger}`"));
            }
            ProtoStmt::Stmt(s) => {
                ctx.lowering_incomplete
                    .push(format!("unsupported top-level ProtoStmt::Stmt ({s:?})"));
            }
        }
        i += 1;
    }
}

fn tuple_project_biterm(base: BiTerm, idx: usize, total: usize) -> BiTerm {
    let mut cur = base;
    for _ in 0..idx {
        cur = BiTerm::snd(cur);
    }
    if idx + 1 < total {
        cur = BiTerm::fst(cur);
    }
    cur
}

fn as_const_int(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => as_const_int(&inner.node).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

fn eval_concrete_for_iter(iter: &Expr) -> Result<Vec<Expr>, String> {
    match iter {
        Expr::List(elems) => {
            if elems.len() > MAX_FOR_UNROLL {
                return Err(format!(
                    "for-loop list length ({}) exceeds unroll cap ({MAX_FOR_UNROLL})",
                    elems.len()
                ));
            }
            Ok(elems.iter().map(|e| e.node.clone()).collect())
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = as_const_int(&start.node)
                .ok_or_else(|| "for-loop range start is not a constant integer".to_string())?;
            let e = as_const_int(&end.node)
                .ok_or_else(|| "for-loop range end is not a constant integer".to_string())?;
            let span = if *inclusive {
                e.checked_sub(s).and_then(|d| d.checked_add(1))
            } else {
                e.checked_sub(s)
            }
            .ok_or_else(|| "for-loop range overflows integer bounds".to_string())?;
            if span <= 0 {
                return Ok(Vec::new());
            }
            if span > MAX_FOR_UNROLL as i128 {
                return Err(format!(
                    "for-loop range length ({span}) exceeds unroll cap ({MAX_FOR_UNROLL})"
                ));
            }
            Ok((0..span).map(|offset| Expr::Int(s + offset)).collect())
        }
        _ => Err("for-loop iterator is not a concrete finite list or constant range".to_string()),
    }
}

fn hex_encode_bytes(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for b in bs {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn bind_oven_pattern_value(
    party: &str,
    pattern: &Pattern,
    bt: BiTerm,
    ctx: &mut OvenLowerCtx,
) {
    match pattern {
        Pattern::Ident(v) => {
            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
            ctx.party_actions.get_mut(party).unwrap().push(BiAction::Let {
                var: v.clone(),
                expr: bt,
            });
        }
        Pattern::Tuple(ps) if ps.len() > 1 => {
            let total = ps.len();
            for (idx, subpat) in ps.iter().enumerate() {
                let proj = tuple_project_biterm(bt.clone(), idx, total);
                bind_oven_pattern_value(party, subpat, proj, ctx);
            }
        }
        Pattern::Wildcard => {}
        other => {
            let idents = oven_pattern_idents(other);
            if idents.len() == 1 {
                let v = idents[0].clone();
                ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Let { var: v, expr: bt });
            } else if idents.len() > 1 {
                let total = idents.len();
                for (idx, v) in idents.into_iter().enumerate() {
                    let proj = tuple_project_biterm(bt.clone(), idx, total);
                    ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Let { var: v, expr: proj });
                }
            } else {
                ctx.lowering_incomplete
                    .push(format!("unsupported binding pattern in `{party}`: {other:?}"));
            }
        }
    }
}

fn lower_oven_stmts(party: &str, stmts: &[Spanned<Stmt>], ctx: &mut OvenLowerCtx) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, .. } => {
                for ident in oven_pattern_idents(pattern) {
                    ctx.party_bound.get_mut(party).unwrap().insert(ident.clone());
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::New { var: ident });
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                let bt = lower_oven_expr_to_biterm(&value.node, party, ctx);
                bind_oven_pattern_value(party, pattern, bt, ctx);
            }
            Stmt::Send { msg, to } => {
                ctx.ensure_party(to);
                let bt = lower_oven_expr_to_biterm(&msg.node, party, ctx);
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Out {
                        channel: format!("{party}_to_{to}"),
                        msg: bt,
                    });
                let fields = oven_expr_field_names(&msg.node);
                ctx.pending_in
                    .entry(to.clone())
                    .or_default()
                    .push((party.to_string(), fields));
            }
            Stmt::Output(expr) => {
                let bt = lower_oven_expr_to_biterm(&expr.node, party, ctx);
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Out {
                        channel: "pub".to_string(),
                        msg: bt,
                    });
            }
            Stmt::Leak(args) => {
                for a in args {
                    let bt = lower_oven_expr_to_biterm(&a.value.node, party, ctx);
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Out {
                            channel: "leak".to_string(),
                            msg: bt,
                        });
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => match &cond.node {
                Expr::Binary {
                    op: BinOp::Eq,
                    lhs,
                    rhs,
                } => {
                    let l = lower_oven_expr_to_biterm(&lhs.node, party, ctx);
                    let r = lower_oven_expr_to_biterm(&rhs.node, party, ctx);
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Guard {
                            lhs: l,
                            rhs: r,
                            negate: false,
                        });
                }
                Expr::Binary {
                    op: BinOp::Ne,
                    lhs,
                    rhs,
                } => {
                    let l = lower_oven_expr_to_biterm(&lhs.node, party, ctx);
                    let r = lower_oven_expr_to_biterm(&rhs.node, party, ctx);
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Guard {
                            lhs: l,
                            rhs: r,
                            negate: true,
                        });
                }
                other => {
                    let l = lower_oven_expr_to_biterm(other, party, ctx);
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Guard {
                            lhs: l,
                            rhs: BiTerm::pub_const("true"),
                            negate: false,
                        });
                }
            },
            Stmt::For { var, iter, body } => match eval_concrete_for_iter(&iter.node) {
                Ok(items) => {
                    for item in items {
                        let item_bt = lower_oven_expr_to_biterm(&item, party, ctx);
                        bind_oven_pattern_value(party, var, item_bt, ctx);
                        lower_oven_stmts(party, body, ctx);
                    }
                }
                Err(reason) => ctx.lowering_incomplete.push(reason),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (l, r, swap) = match &cond.node {
                    Expr::Binary {
                        op: BinOp::Eq,
                        lhs,
                        rhs,
                    } => (
                        lower_oven_expr_to_biterm(&lhs.node, party, ctx),
                        lower_oven_expr_to_biterm(&rhs.node, party, ctx),
                        false,
                    ),
                    Expr::Binary {
                        op: BinOp::Ne,
                        lhs,
                        rhs,
                    } => (
                        lower_oven_expr_to_biterm(&lhs.node, party, ctx),
                        lower_oven_expr_to_biterm(&rhs.node, party, ctx),
                        true,
                    ),
                    Expr::Unary {
                        op: UnaryOp::Not,
                        expr,
                    } => match &expr.node {
                        Expr::Binary {
                            op: BinOp::Eq,
                            lhs,
                            rhs,
                        } => (
                            lower_oven_expr_to_biterm(&lhs.node, party, ctx),
                            lower_oven_expr_to_biterm(&rhs.node, party, ctx),
                            true,
                        ),
                        Expr::Binary {
                            op: BinOp::Ne,
                            lhs,
                            rhs,
                        } => (
                            lower_oven_expr_to_biterm(&lhs.node, party, ctx),
                            lower_oven_expr_to_biterm(&rhs.node, party, ctx),
                            false,
                        ),
                        inner => (
                            lower_oven_expr_to_biterm(inner, party, ctx),
                            BiTerm::pub_const("true"),
                            true,
                        ),
                    },
                    other => (
                        lower_oven_expr_to_biterm(other, party, ctx),
                        BiTerm::pub_const("true"),
                        false,
                    ),
                };
                let saved = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
                lower_oven_stmts(party, then_branch, ctx);
                let then_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
                if let Some(eb) = else_branch {
                    lower_oven_stmts(party, eb, ctx);
                }
                let else_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
                let (tb, eb) = if swap {
                    (else_acts, then_acts)
                } else {
                    (then_acts, else_acts)
                };
                let acts = ctx.party_actions.get_mut(party).unwrap();
                *acts = saved;
                acts.push(BiAction::IfElse {
                    lhs: l,
                    rhs: r,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            Stmt::While { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::While in `{party}`")),
            Stmt::Loop { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Loop in `{party}`")),
            Stmt::Match { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Match in `{party}`")),
            Stmt::Return(_) => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Return in `{party}`")),
            Stmt::Recv { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Recv in `{party}`")),
            Stmt::Deliver { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Deliver in `{party}`")),
            other => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt in `{party}`: {other:?}")),
        }
    }
}

fn lower_oven_expr_to_biterm(expr: &Expr, party: &str, ctx: &mut OvenLowerCtx) -> BiTerm {
    match expr {
        Expr::Ident(id) => {
            if ctx
                .party_bound
                .get(party)
                .is_some_and(|b| b.contains(id))
            {
                BiTerm::var(id)
            } else {
                ctx.public_names.insert(id.clone());
                BiTerm::pub_const(id)
            }
        }
        Expr::Int(n) => {
            let s = n.to_string();
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::BigInt(s) => {
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Float(f) => {
            let s = f.to_string();
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Bool(b) => BiTerm::pub_const(b.to_string()),
        Expr::Str(s) => {
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Bits { raw, .. } => {
            ctx.public_names.insert(raw.clone());
            BiTerm::pub_const(raw)
        }
        Expr::HexBytes(bs) => {
            let s = format!("hex_{}", hex_encode_bytes(bs));
            ctx.public_names.insert(s.clone());
            BiTerm::pub_const(s)
        }
        Expr::Tuple(elems) => BiTerm::tuple(
            elems
                .iter()
                .map(|e| lower_oven_expr_to_biterm(&e.node, party, ctx))
                .collect(),
        ),
        Expr::List(elems) => BiTerm::app(
            "list",
            elems
                .iter()
                .map(|e| lower_oven_expr_to_biterm(&e.node, party, ctx))
                .collect(),
        ),
        Expr::Field { base, field } => BiTerm::app(
            format!("field_{field}"),
            vec![lower_oven_expr_to_biterm(&base.node, party, ctx)],
        ),
        Expr::Index { base, index } => BiTerm::app(
            "index",
            vec![
                lower_oven_expr_to_biterm(&base.node, party, ctx),
                lower_oven_expr_to_biterm(&index.node, party, ctx),
            ],
        ),
        Expr::Unary { op, expr: inner } => BiTerm::app(
            format!("unary_{op:?}").to_lowercase(),
            vec![lower_oven_expr_to_biterm(&inner.node, party, ctx)],
        ),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => BiTerm::app(
            "if_expr",
            vec![
                lower_oven_expr_to_biterm(&cond.node, party, ctx),
                lower_oven_expr_to_biterm(&then_expr.node, party, ctx),
                lower_oven_expr_to_biterm(&else_expr.node, party, ctx),
            ],
        ),
        Expr::Binary { op, lhs, rhs } => {
            let l = lower_oven_expr_to_biterm(&lhs.node, party, ctx);
            let r = lower_oven_expr_to_biterm(&rhs.node, party, ctx);
            match op {
                BinOp::Xor => BiTerm::xor(l, r),
                BinOp::Pow => BiTerm::dh_exp(l, r),
                BinOp::Concat => BiTerm::pair(l, r),
                BinOp::Mul => {
                    if matches!(&r.left, Term::Pub(s) if s == "g" || s == "G") {
                        BiTerm::dh_exp(r, l)
                    } else if matches!(&l.left, Term::Pub(s) if s == "g" || s == "G") {
                        BiTerm::dh_exp(l, r)
                    } else {
                        BiTerm::app("mul", vec![l, r])
                    }
                }
                _ => BiTerm::app(format!("{op:?}").to_lowercase(), vec![l, r]),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = oven_callee_name(&callee.node);
            let lc = name.to_lowercase();
            // Native `diff(left_expr, right_expr)` bi-process annotation!
            if lc == "diff" && args.len() == 2 {
                ctx.diff_sites += 1;
                let l = lower_oven_expr_to_biterm(&args[0].value.node, party, ctx);
                let r = lower_oven_expr_to_biterm(&args[1].value.node, party, ctx);
                return BiTerm::diff(l.left, r.right);
            }
            let lowered: Vec<BiTerm> = args
                .iter()
                .map(|a| lower_oven_expr_to_biterm(&a.value.node, party, ctx))
                .collect();
            let is_sym_enc = lc == "encrypt"
                || lc == "aead_enc"
                || lc == "aead_encrypt"
                || lc.ends_with(".encrypt")
                || lc.ends_with(".aead_enc")
                || lc.ends_with(".aead_encrypt");
            let is_sym_dec = lc == "decrypt"
                || lc == "aead_dec"
                || lc == "aead_decrypt"
                || lc.ends_with(".decrypt")
                || lc.ends_with(".aead_dec")
                || lc.ends_with(".aead_decrypt");
            if lc == "senc" {
                return match lowered.as_slice() {
                    [pt, k] => BiTerm::senc(pt.clone(), k.clone()),
                    [k, n, pt] => BiTerm::senc(pt.clone(), BiTerm::kdf(vec![k.clone(), n.clone()])),
                    [k, n, ad, pt] => BiTerm::senc(
                        pt.clone(),
                        BiTerm::kdf(vec![k.clone(), n.clone(), ad.clone()]),
                    ),
                    _ => BiTerm::app(name, lowered),
                };
            }
            if is_sym_enc {
                return match lowered.as_slice() {
                    [k, pt] => BiTerm::senc(pt.clone(), k.clone()),
                    [k, n, pt] => BiTerm::senc(pt.clone(), BiTerm::kdf(vec![k.clone(), n.clone()])),
                    [k, n, ad, pt] => BiTerm::senc(
                        pt.clone(),
                        BiTerm::kdf(vec![k.clone(), n.clone(), ad.clone()]),
                    ),
                    _ => BiTerm::app(name, lowered),
                };
            }
            if lc == "sdec" {
                return match lowered.as_slice() {
                    [ct, k] => BiTerm::sdec(ct.clone(), k.clone()).normalize(),
                    [k, n, ct] => BiTerm::sdec(ct.clone(), BiTerm::kdf(vec![k.clone(), n.clone()]))
                        .normalize(),
                    [k, n, ad, ct, ..] => BiTerm::sdec(
                        ct.clone(),
                        BiTerm::kdf(vec![k.clone(), n.clone(), ad.clone()]),
                    )
                    .normalize(),
                    _ => BiTerm::app(name, lowered),
                };
            }
            if is_sym_dec {
                return match lowered.as_slice() {
                    [k, ct] => BiTerm::sdec(ct.clone(), k.clone()).normalize(),
                    [k, n, ct] => BiTerm::sdec(ct.clone(), BiTerm::kdf(vec![k.clone(), n.clone()]))
                        .normalize(),
                    [k, n, ad, ct, ..] => BiTerm::sdec(
                        ct.clone(),
                        BiTerm::kdf(vec![k.clone(), n.clone(), ad.clone()]),
                    )
                    .normalize(),
                    _ => BiTerm::app(name, lowered),
                };
            }
            match lc.as_str() {
                "h" | "hash" | "sha256" | "blake3" => BiTerm::hash(BiTerm::tuple(lowered)),
                "kdf" | "hkdf" | "hmac" => BiTerm::kdf(lowered),
                "aenc" if lowered.len() >= 2 => {
                    BiTerm::aenc(lowered[0].clone(), lowered[1].clone())
                }
                "adec" if lowered.len() >= 2 => {
                    BiTerm::adec(lowered[0].clone(), lowered[1].clone())
                }
                "sign" if lowered.len() >= 2 => {
                    BiTerm::sign(lowered[0].clone(), lowered[1].clone())
                }
                "open_sig" if lowered.len() >= 2 => {
                    BiTerm::open_sig(lowered[0].clone(), lowered[1].clone())
                }
                "verify" if lowered.len() >= 3 => BiTerm::verify_sig(
                    lowered[0].clone(),
                    lowered[1].clone(),
                    lowered[2].clone(),
                ),
                "pk" | "pubkey" if !lowered.is_empty() => BiTerm::pk(lowered[0].clone()),
                "exp" | "dh" | "dh_exp" if lowered.len() >= 2 => {
                    BiTerm::dh_exp(lowered[0].clone(), lowered[1].clone())
                }
                "pair_e" | "pairing" if lowered.len() >= 2 => {
                    ctx.enable_pairings = true;
                    BiTerm::pair_e(lowered[0].clone(), lowered[1].clone())
                }
                "fst" if !lowered.is_empty() => BiTerm::fst(lowered[0].clone()),
                "snd" if !lowered.is_empty() => BiTerm::snd(lowered[0].clone()),
                _ => BiTerm::app(name, lowered),
            }
        }
        other => {
            ctx.lowering_incomplete
                .push(format!("unsupported Expr in `{party}`: {other:?}"));
            BiTerm::pub_const("unsupported_expr")
        }
    }
}

fn oven_callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", oven_callee_name(&base.node)),
        _ => "call".to_string(),
    }
}

fn oven_pattern_idents(pat: &Pattern) -> Vec<String> {
    match pat {
        Pattern::Ident(s) => vec![s.clone()],
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().flat_map(oven_pattern_idents).collect()
        }
        _ => Vec::new(),
    }
}

fn oven_expr_field_names(expr: &Expr) -> Vec<String> {
    match expr {
        Expr::Ident(id) => vec![id.clone()],
        Expr::Tuple(elems) => elems
            .iter()
            .enumerate()
            .map(|(i, e)| match &e.node {
                Expr::Ident(id) => id.clone(),
                _ => format!("f{i}"),
            })
            .collect(),
        _ => Vec::new(),
    }
}
