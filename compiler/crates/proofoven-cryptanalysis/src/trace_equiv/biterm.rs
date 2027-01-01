use serde::{Deserialize, Serialize};

use crate::symbolic_msr::{Subst, Term};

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
                let app = Term::app(n.clone(), out);
                if n == "verify"
                    && matches!(&app, Term::App(_, a) if a.len() == 3)
                    && matches!(app.normalize(), Term::Pub(ref s) if s == "true")
                {
                    Ok(Term::pub_const("bool:true"))
                } else if n == "mac_verify_eq" {
                    if let Term::App(_, ref a) = app {
                        if a.len() == 2 {
                            if let Some(b) = eval_mac_verify_term(&a[0], &a[1]) {
                                return Ok(b);
                            }
                        }
                    }
                    Ok(app)
                } else {
                    Ok(app)
                }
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

pub(super) fn eval_mac_verify_term(tag: &Term, expected: &Term) -> Option<Term> {
    let t = tag.normalize();
    let e = expected.normalize();
    if t.eq_modulo(&e) {
        Some(Term::pub_const("bool:true"))
    } else if t.is_ground() && e.is_ground() {
        Some(Term::pub_const("bool:false"))
    } else {
        None
    }
}

/// Check whether a ground/symbolic term contains an unreduced destructor at top level.
pub(super) fn is_unreduced_destructor(t: &Term) -> bool {
    matches!(
        t,
        Term::App(name, _)
            if matches!(
                name.as_str(),
                "fst" | "snd" | "sdec" | "adec" | "open_sig" | "verify"
            )
    )
}
