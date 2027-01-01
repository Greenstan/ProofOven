use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Symbolic Dolev–Yao cryptographic term.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Fresh(String, u32),
    Pub(String),
    Pair(Box<Term>, Box<Term>),
    AEnc(Box<Term>, Box<Term>),
    SEnc(Box<Term>, Box<Term>),
    Sign(Box<Term>, Box<Term>),
    Hash(Box<Term>),
    DhExp(Box<Term>, Box<Term>),
    Xor(Box<Term>, Box<Term>),
    Kdf(Vec<Term>),
    App(String, Vec<Term>),
}

impl Term {
    pub fn var(name: impl Into<String>) -> Self {
        Term::Var(name.into())
    }

    pub fn fresh(name: impl Into<String>, id: u32) -> Self {
        Term::Fresh(name.into(), id)
    }

    pub fn pub_const(name: impl Into<String>) -> Self {
        Term::Pub(name.into())
    }

    pub fn pair(a: Term, b: Term) -> Self {
        Term::Pair(Box::new(a), Box::new(b))
    }

    pub fn tuple(mut items: Vec<Term>) -> Self {
        if items.is_empty() {
            return Term::pub_const("unit");
        }
        let last = items.pop().unwrap();
        items
            .into_iter()
            .rev()
            .fold(last, |acc, elem| Term::pair(elem, acc))
    }

    pub fn aenc(msg: Term, pk: Term) -> Self {
        Term::AEnc(Box::new(msg), Box::new(pk))
    }

    pub fn senc(msg: Term, key: Term) -> Self {
        Term::SEnc(Box::new(msg), Box::new(key))
    }

    pub fn sign(msg: Term, sk: Term) -> Self {
        Term::Sign(Box::new(msg), Box::new(sk))
    }

    pub fn hash(msg: Term) -> Self {
        Term::Hash(Box::new(msg))
    }

    pub fn dh_exp(base: Term, exp: Term) -> Self {
        Term::DhExp(Box::new(base), Box::new(exp))
    }

    pub fn xor(lhs: Term, rhs: Term) -> Self {
        Term::Xor(Box::new(lhs), Box::new(rhs))
    }

    pub fn kdf(args: Vec<Term>) -> Self {
        Term::Kdf(args)
    }

    pub fn app(name: impl Into<String>, args: Vec<Term>) -> Self {
        Term::App(name.into(), args)
    }

    pub fn pk(sk: Term) -> Self {
        Term::app("pk", vec![sk])
    }

    pub fn sdec(ct: Term, key: Term) -> Self {
        Term::app("sdec", vec![ct, key])
    }

    pub fn adec(ct: Term, sk: Term) -> Self {
        Term::app("adec", vec![ct, sk])
    }

    pub fn fst(p: Term) -> Self {
        Term::app("fst", vec![p])
    }

    pub fn snd(p: Term) -> Self {
        Term::app("snd", vec![p])
    }

    pub fn open_sig(sig: Term, pk: Term) -> Self {
        Term::app("open_sig", vec![sig, pk])
    }

    pub fn verify_sig(sig: Term, msg: Term, pk: Term) -> Self {
        Term::app("verify", vec![sig, msg, pk])
    }

    pub fn pair_e(a: Term, b: Term) -> Self {
        Term::app("pair_e", vec![a, b])
    }

    pub fn zero() -> Self {
        Term::Pub("zero".to_string())
    }

    pub fn one() -> Self {
        Term::Pub("one".to_string())
    }

    pub fn generator() -> Self {
        Term::Pub("g".to_string())
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Term::Pub(s) if s == "zero")
    }

    pub fn is_one(&self) -> bool {
        matches!(self, Term::Pub(s) if s == "one")
    }

    pub fn is_ground(&self) -> bool {
        match self {
            Term::Var(_) => false,
            Term::Fresh(_, _) | Term::Pub(_) => true,
            Term::Hash(a) => a.is_ground(),
            Term::Pair(a, b)
            | Term::AEnc(a, b)
            | Term::SEnc(a, b)
            | Term::Sign(a, b)
            | Term::DhExp(a, b)
            | Term::Xor(a, b) => a.is_ground() && b.is_ground(),
            Term::Kdf(args) | Term::App(_, args) => args.iter().all(Term::is_ground),
        }
    }

    pub fn contains_var(&self, var_name: &str) -> bool {
        match self {
            Term::Var(v) => v == var_name,
            Term::Fresh(_, _) | Term::Pub(_) => false,
            Term::Hash(a) => a.contains_var(var_name),
            Term::Pair(a, b)
            | Term::AEnc(a, b)
            | Term::SEnc(a, b)
            | Term::Sign(a, b)
            | Term::DhExp(a, b)
            | Term::Xor(a, b) => a.contains_var(var_name) || b.contains_var(var_name),
            Term::Kdf(args) | Term::App(_, args) => args.iter().any(|t| t.contains_var(var_name)),
        }
    }

    pub fn vars(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        self.collect_vars(&mut out);
        out
    }

    fn collect_vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Term::Var(v) => {
                out.insert(v.clone());
            }
            Term::Fresh(_, _) | Term::Pub(_) => {}
            Term::Hash(a) => a.collect_vars(out),
            Term::Pair(a, b)
            | Term::AEnc(a, b)
            | Term::SEnc(a, b)
            | Term::Sign(a, b)
            | Term::DhExp(a, b)
            | Term::Xor(a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            Term::Kdf(args) | Term::App(_, args) => {
                for a in args {
                    a.collect_vars(out);
                }
            }
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => 0,
            Term::Hash(a) => 1 + a.depth(),
            Term::Pair(a, b)
            | Term::AEnc(a, b)
            | Term::SEnc(a, b)
            | Term::Sign(a, b)
            | Term::DhExp(a, b)
            | Term::Xor(a, b) => 1 + a.depth().max(b.depth()),
            Term::Kdf(args) | Term::App(_, args) => {
                1 + args.iter().map(Term::depth).max().unwrap_or(0)
            }
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => 1,
            Term::Hash(a) => 1 + a.size(),
            Term::Pair(a, b)
            | Term::AEnc(a, b)
            | Term::SEnc(a, b)
            | Term::Sign(a, b)
            | Term::DhExp(a, b)
            | Term::Xor(a, b) => 1 + a.size() + b.size(),
            Term::Kdf(args) | Term::App(_, args) => 1 + args.iter().map(Term::size).sum::<usize>(),
        }
    }

    /// Equational normalization to canonical normal form modulo:
    /// - Projections (`fst`, `snd`)
    /// - Symmetric & asymmetric decryption cancellation (`sdec`, `adec`, `open_sig`, `verify`)
    /// - Diffie–Hellman exponent commutativity & inverse cancellation
    /// - XOR associative/commutative canonicalization & self-cancellation (`x ^ x = zero`, `x ^ zero = x`)
    /// - Bilinear pairing exponent lifting (`pair_e(g1^a, g2^b) == pair_e(g1^b, g2^a)`)
    pub fn normalize(&self) -> Term {
        let mut cur = self.normalize_once();
        for _ in 0..8 {
            let next = cur.normalize_once();
            if next == cur {
                return cur;
            }
            cur = next;
        }
        cur
    }

    fn normalize_once(&self) -> Term {
        match self {
            Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => self.clone(),
            Term::Pair(a, b) => Term::pair(a.normalize_once(), b.normalize_once()),
            Term::AEnc(m, k) => Term::aenc(m.normalize_once(), k.normalize_once()),
            Term::SEnc(m, k) => Term::senc(m.normalize_once(), k.normalize_once()),
            Term::Sign(m, k) => Term::sign(m.normalize_once(), k.normalize_once()),
            Term::Hash(a) => Term::hash(a.normalize_once()),
            Term::Kdf(args) => Term::kdf(args.iter().map(Term::normalize_once).collect()),
            Term::DhExp(base, exp) => {
                let nb = base.normalize_once();
                let ne = exp.normalize_once();
                let (root, mut exps) = flatten_dh(&nb);
                exps.push(ne);
                rebuild_dh(root, exps)
            }
            Term::Xor(lhs, rhs) => {
                let nl = lhs.normalize_once();
                let nr = rhs.normalize_once();
                let mut ops = Vec::new();
                flatten_xor(&nl, &mut ops);
                flatten_xor(&nr, &mut ops);
                rebuild_xor(ops)
            }
            Term::App(name, args) => {
                let nargs: Vec<Term> = args.iter().map(Term::normalize_once).collect();
                match (name.as_str(), nargs.as_slice()) {
                    ("fst", [Term::Pair(a, _)]) => (**a).clone(),
                    ("snd", [Term::Pair(_, b)]) => (**b).clone(),
                    ("sdec", [Term::SEnc(m, k1), k2]) if k1.as_ref() == k2 => (**m).clone(),
                    ("adec", [Term::AEnc(m, pk_term), sk2]) => {
                        if let Term::App(pk_fn, pk_args) = pk_term.as_ref() {
                            if pk_fn == "pk" && pk_args.len() == 1 && &pk_args[0] == sk2 {
                                return (**m).clone();
                            }
                        }
                        Term::App(name.clone(), nargs)
                    }
                    ("open_sig", [Term::Sign(m, sk1), pk_term]) => {
                        if let Term::App(pk_fn, pk_args) = pk_term {
                            if pk_fn == "pk" && pk_args.len() == 1 && &pk_args[0] == sk1.as_ref() {
                                return (**m).clone();
                            }
                        }
                        Term::App(name.clone(), nargs)
                    }
                    ("verify", [Term::Sign(m1, sk1), m2, pk_term]) => {
                        if let Term::App(pk_fn, pk_args) = pk_term {
                            if pk_fn == "pk"
                                && pk_args.len() == 1
                                && &pk_args[0] == sk1.as_ref()
                                && m1.as_ref() == m2
                            {
                                return Term::pub_const("true");
                            }
                        }
                        Term::App(name.clone(), nargs)
                    }
                    ("verify", [Term::Sign(m1, sk1), pk_term]) => {
                        if let Term::App(pk_fn, pk_args) = pk_term {
                            if pk_fn == "pk" && pk_args.len() == 1 && &pk_args[0] == sk1.as_ref() {
                                return (**m1).clone();
                            }
                        }
                        Term::App(name.clone(), nargs)
                    }
                    ("inv", [inner]) => normalize_inv_term(inner),
                    ("pair_e", [lhs, rhs]) => {
                        let (base1, mut exps1) = flatten_dh(lhs);
                        let (base2, exps2) = flatten_dh(rhs);
                        exps1.extend(exps2);
                        let pair_base = Term::App("pair_e".to_string(), vec![base1, base2]);
                        rebuild_dh(pair_base, exps1)
                    }
                    _ => Term::App(name.clone(), nargs),
                }
            }
        }
    }

    /// Equational equality check (`self.normalize() == other.normalize()`).
    pub fn eq_modulo(&self, other: &Term) -> bool {
        self.normalize() == other.normalize()
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Var(v) => write!(f, "?{v}"),
            Term::Fresh(name, id) => write!(f, "~{name}#{id}"),
            Term::Pub(s) => write!(f, "{s}"),
            Term::Pair(a, b) => write!(f, "<{a}, {b}>"),
            Term::AEnc(m, k) => write!(f, "aenc({m}, {k})"),
            Term::SEnc(m, k) => write!(f, "senc({m}, {k})"),
            Term::Sign(m, k) => write!(f, "sign({m}, {k})"),
            Term::Hash(m) => write!(f, "H({m})"),
            Term::DhExp(b, e) => write!(f, "exp({b}, {e})"),
            Term::Xor(a, b) => write!(f, "({a} ^ {b})"),
            Term::Kdf(args) => {
                write!(f, "kdf(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Term::App(name, args) => {
                write!(f, "{name}(")?;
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

pub(super) fn flatten_dh(term: &Term) -> (Term, Vec<Term>) {
    let mut exps = Vec::new();
    let mut cur = term;
    while let Term::DhExp(base, exp) = cur {
        exps.push((**exp).clone());
        cur = base;
    }
    (cur.clone(), exps)
}

fn normalize_inv_term(inner: &Term) -> Term {
    match inner {
        Term::App(name, args) if name == "inv" && args.len() == 1 => args[0].clone(),
        Term::App(name, args) if name == "mul" && !args.is_empty() => Term::App(
            "mul".to_string(),
            args.iter()
                .map(|a| normalize_inv_term(a))
                .collect(),
        ),
        Term::Pub(s) if s == "one" => Term::one(),
        other => Term::App("inv".to_string(), vec![other.clone()]),
    }
}

fn flatten_mul_factors(term: &Term, out: &mut Vec<Term>) {
    match term {
        Term::App(name, args) if name == "mul" => {
            for a in args {
                flatten_mul_factors(a, out);
            }
        }
        other => out.push(other.clone()),
    }
}

fn terms_are_inv_pair(a: &Term, b: &Term) -> bool {
    if let Term::App(name, args) = a {
        if name == "inv" && args.len() == 1 && &args[0] == b {
            return true;
        }
    }
    if let Term::App(name, args) = b {
        if name == "inv" && args.len() == 1 && &args[0] == a {
            return true;
        }
    }
    if matches!(a, Term::App(n, _) if n == "mul") || matches!(b, Term::App(n, _) if n == "mul") {
        let mut fa = Vec::new();
        let mut fb = Vec::new();
        flatten_mul_factors(a, &mut fa);
        flatten_mul_factors(b, &mut fb);
        if fa.len() == fb.len() && fa.len() >= 2 {
            let mut used = vec![false; fb.len()];
            let all_match = fa.iter().all(|x| {
                if let Some(pos) = fb
                    .iter()
                    .enumerate()
                    .position(|(j, y)| !used[j] && terms_are_inv_pair(x, y))
                {
                    used[pos] = true;
                    true
                } else {
                    false
                }
            });
            if all_match {
                return true;
            }
        }
    }
    false
}

pub(super) fn rebuild_dh(root: Term, raw_exps: Vec<Term>) -> Term {
    let mut exps: Vec<Term> = raw_exps
        .into_iter()
        .map(|e| match e {
            Term::App(name, args) if name == "inv" && args.len() == 1 => {
                normalize_inv_term(&args[0])
            }
            other => other,
        })
        .filter(|e| !e.is_one())
        .collect();
    // Cancel x with inv(x) (including inv(x * y) = inv(x) * inv(y) vs x * y)
    let mut canceled = true;
    while canceled {
        canceled = false;
        'outer: for i in 0..exps.len() {
            for j in (i + 1)..exps.len() {
                if terms_are_inv_pair(&exps[i], &exps[j]) {
                    exps.remove(j);
                    exps.remove(i);
                    canceled = true;
                    break 'outer;
                }
            }
        }
    }
    exps.sort();
    exps.into_iter().fold(root, Term::dh_exp)
}

pub(super) fn flatten_xor(term: &Term, out: &mut Vec<Term>) {
    match term {
        Term::Xor(a, b) => {
            flatten_xor(a, out);
            flatten_xor(b, out);
        }
        t if t.is_zero() => {}
        t => out.push(t.clone()),
    }
}

pub(super) fn rebuild_xor(mut ops: Vec<Term>) -> Term {
    ops.retain(|t| !t.is_zero());
    ops.sort();
    let mut reduced: Vec<Term> = Vec::with_capacity(ops.len());
    for op in ops {
        if reduced.last() == Some(&op) {
            reduced.pop();
        } else {
            reduced.push(op);
        }
    }
    if reduced.is_empty() {
        return Term::zero();
    }
    let mut iter = reduced.into_iter();
    let first = iter.next().unwrap();
    iter.fold(first, Term::xor)
}
