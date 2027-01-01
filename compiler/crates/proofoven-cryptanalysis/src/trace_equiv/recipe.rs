use std::fmt;

use serde::{Deserialize, Serialize};

use crate::symbolic_msr::Term;

use super::biterm::is_unreduced_destructor;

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
