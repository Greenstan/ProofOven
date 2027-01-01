#![forbid(unsafe_code)]

//! Tier-0 Clean-Room Rust Horn-Clause + Stateful Multiset Rewriting (MSR)
//! Symbolic Protocol Verification Engine.
//!
//! Pure-Rust, `wasm32`-compatible implementation with zero external solver dependencies:
//! 1. Dolev–Yao term algebra with equational normalization (DH commutativity,
//!    symmetric/asymmetric decryption cancellation, XOR AC-cancellation,
//!    bilinear pairing `pair_e`) and Robinson + finite-variant equational unification.
//! 2. Engine A — ProVerif-style Horn-clause ordered resolution with subsumption pruning,
//!    explicit safety budgets, and derivation-tree trace reconstruction.
//! 3. Engine B — Tamarin-style Stateful Multiset Rewriting (MSR) with linear-fact
//!    consumption, Dolev–Yao intruder knowledge closure, pattern-guided active synthesis,
//!    and trace property checkers (Secrecy, Injective Agreement, Forward Secrecy,
//!    Post-Compromise Security, Revocation Enforcement).
//! 4. Automatic `.oven` `TypedIr` → MSR lowering (`lower_ir_to_msr_models`,
//!    `analyze_ir_symbolic`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use proofoven_ir::call_schema::{
    classify_verify_owner_with_schemes, resolve_call_args_aead_flex, VerifyKind,
};
use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::{CorruptionMode, TypedIr};
use proofoven_syntax::{
    BinOp, CallArg, Expr, Pattern, ProtoStmt, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};

// ============================================================================
// 1. Dolev–Yao Term Algebra, Equational Normalization & Unification
// ============================================================================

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

fn flatten_dh(term: &Term) -> (Term, Vec<Term>) {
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

fn rebuild_dh(root: Term, raw_exps: Vec<Term>) -> Term {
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

fn flatten_xor(term: &Term, out: &mut Vec<Term>) {
    match term {
        Term::Xor(a, b) => {
            flatten_xor(a, out);
            flatten_xor(b, out);
        }
        t if t.is_zero() => {}
        t => out.push(t.clone()),
    }
}

fn rebuild_xor(mut ops: Vec<Term>) -> Term {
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

/// First-order substitution mapping variable names to terms.
pub type Subst = BTreeMap<String, Term>;

/// Apply a substitution to a term and normalize the result modulo the equational theory.
pub fn apply_subst(term: &Term, subst: &Subst) -> Term {
    apply_subst_raw(term, subst).normalize()
}

fn apply_subst_raw(term: &Term, subst: &Subst) -> Term {
    match term {
        Term::Var(v) => match subst.get(v) {
            Some(replacement) => replacement.clone(),
            None => Term::Var(v.clone()),
        },
        Term::Fresh(_, _) | Term::Pub(_) => term.clone(),
        Term::Pair(a, b) => Term::pair(apply_subst_raw(a, subst), apply_subst_raw(b, subst)),
        Term::AEnc(m, k) => Term::aenc(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::SEnc(m, k) => Term::senc(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::Sign(m, k) => Term::sign(apply_subst_raw(m, subst), apply_subst_raw(k, subst)),
        Term::Hash(a) => Term::hash(apply_subst_raw(a, subst)),
        Term::DhExp(b, e) => Term::dh_exp(apply_subst_raw(b, subst), apply_subst_raw(e, subst)),
        Term::Xor(a, b) => Term::xor(apply_subst_raw(a, subst), apply_subst_raw(b, subst)),
        Term::Kdf(args) => Term::kdf(args.iter().map(|a| apply_subst_raw(a, subst)).collect()),
        Term::App(name, args) => Term::app(
            name.clone(),
            args.iter().map(|a| apply_subst_raw(a, subst)).collect(),
        ),
    }
}

/// Compose two substitutions: `(second ∘ first)(x) = second(first(x))`.
pub fn compose_subst(first: &Subst, second: &Subst) -> Subst {
    let mut out = BTreeMap::new();
    for (k, v) in first {
        let applied = apply_subst(v, second);
        if applied != Term::Var(k.clone()) {
            out.insert(k.clone(), applied);
        }
    }
    for (k, v) in second {
        if !out.contains_key(k) {
            let norm = v.normalize();
            if norm != Term::Var(k.clone()) {
                out.insert(k.clone(), norm);
            }
        }
    }
    out
}

/// First-order Robinson unification with occurs-check over normalized terms,
/// with equational alignment for DH exponent commutativity and XOR commutativity.
pub fn unify(t1: &Term, t2: &Term) -> Option<Subst> {
    let n1 = t1.normalize();
    let n2 = t2.normalize();
    if let Some(s) = unify_robinson_pairs(vec![(n1.clone(), n2.clone())], BTreeMap::new()) {
        return Some(s);
    }
    unify_equational(&n1, &n2).into_iter().next()
}

/// Pure Robinson unification with occurs-check over a queue of term equations.
fn unify_robinson_pairs(mut eqs: Vec<(Term, Term)>, mut subst: Subst) -> Option<Subst> {
    while let Some((raw_l, raw_r)) = eqs.pop() {
        let l = apply_subst(&raw_l, &subst);
        let r = apply_subst(&raw_r, &subst);
        if l == r {
            continue;
        }
        match (l, r) {
            (Term::Var(v), t) | (t, Term::Var(v)) => {
                if t.contains_var(&v) {
                    return None; // Occurs-check failure
                }
                let mut single = BTreeMap::new();
                single.insert(v, t);
                subst = compose_subst(&subst, &single);
            }
            (Term::Pair(a1, b1), Term::Pair(a2, b2))
            | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
            | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
            | (Term::Sign(a1, b1), Term::Sign(a2, b2))
            | (Term::DhExp(a1, b1), Term::DhExp(a2, b2))
            | (Term::Xor(a1, b1), Term::Xor(a2, b2)) => {
                eqs.push((*a1, *a2));
                eqs.push((*b1, *b2));
            }
            (Term::Hash(a1), Term::Hash(a2)) => {
                eqs.push((*a1, *a2));
            }
            (Term::Kdf(args1), Term::Kdf(args2)) if args1.len() == args2.len() => {
                for (x, y) in args1.into_iter().zip(args2) {
                    eqs.push((x, y));
                }
            }
            (Term::App(n1, args1), Term::App(n2, args2))
                if n1 == n2 && args1.len() == args2.len() =>
            {
                for (x, y) in args1.into_iter().zip(args2) {
                    eqs.push((x, y));
                }
            }
            _ => return None,
        }
    }
    Some(subst)
}

/// Finite-variant equational unification modulo DH commutativity, XOR cancellation/AC,
/// and bilinear pairing `pair_e`.
pub fn unify_equational(t1: &Term, t2: &Term) -> Vec<Subst> {
    let n1 = t1.normalize();
    let n2 = t2.normalize();

    if !term_has_eq_ops(&n1) && !term_has_eq_ops(&n2) {
        return unify_robinson_pairs(vec![(n1, n2)], BTreeMap::new())
            .into_iter()
            .collect();
    }

    let mut results = Vec::new();
    let mut seen: BTreeSet<Subst> = BTreeSet::new();

    let mut push = |s: Subst| {
        if seen.insert(s.clone()) {
            results.push(s);
        }
    };

    if let Some(s) = unify_robinson_pairs(vec![(n1.clone(), n2.clone())], BTreeMap::new()) {
        push(s);
    }

    // 1. DH exponent splitting & permutation unification (also handles lifted `pair_e` exponents!)
    match (&n1, &n2) {
        (Term::DhExp(_, _), Term::DhExp(_, _)) => {
            let (root1, exps1) = flatten_dh(&n1);
            let (root2, exps2) = flatten_dh(&n2);

            // Case 1a: Same exponent multiplicity — try exponent permutations (for len <= 4).
            if exps1.len() == exps2.len() && exps1.len() <= 4 {
                for perm in permutations(exps2.len()) {
                    let mut eqs = vec![(root1.clone(), root2.clone())];
                    for (i, &j) in perm.iter().enumerate() {
                        eqs.push((exps1[i].clone(), exps2[j].clone()));
                    }
                    if let Some(s) = unify_robinson_pairs(eqs, BTreeMap::new()) {
                        push(s);
                    }
                }
            }

            // Case 1b: One side is `DhExp(Var(B), E)` and the other has >= 2 exponents:
            // split any single exponent `e_i` as `E`, binding `B` to the remaining DH tower.
            if let Term::DhExp(b1, e1) = &n1 {
                if matches!(b1.as_ref(), Term::Var(_)) && exps2.len() >= 2 {
                    for i in 0..exps2.len() {
                        let mut rest = exps2.clone();
                        let picked = rest.remove(i);
                        let rem_base = rebuild_dh(root2.clone(), rest);
                        if let Some(s) = unify_robinson_pairs(
                            vec![((**b1).clone(), rem_base), ((**e1).clone(), picked)],
                            BTreeMap::new(),
                        ) {
                            push(s);
                        }
                    }
                }
            }
            if let Term::DhExp(b2, e2) = &n2 {
                if matches!(b2.as_ref(), Term::Var(_)) && exps1.len() >= 2 {
                    for i in 0..exps1.len() {
                        let mut rest = exps1.clone();
                        let picked = rest.remove(i);
                        let rem_base = rebuild_dh(root1.clone(), rest);
                        if let Some(s) = unify_robinson_pairs(
                            vec![((**b2).clone(), rem_base), ((**e2).clone(), picked)],
                            BTreeMap::new(),
                        ) {
                            push(s);
                        }
                    }
                }
            }
        }
        _ => {}
    }

    // 2. XOR finite-variant / AC unification:
    //    `xor(Var(X), A) = B`  ==>  `X = xor(A, B).normalize()`
    //    and commutative splits `xor(p1, p2) = xor(a, b)`
    if matches!(&n1, Term::Xor(_, _)) || matches!(&n2, Term::Xor(_, _)) {
        unify_xor_variants(&n1, &n2, &mut push);
        unify_xor_variants(&n2, &n1, &mut push);
    }

    // 3. Recursive structural equational unification for compound terms wrapping DH/XOR
    match (&n1, &n2) {
        (Term::Pair(a1, b1), Term::Pair(a2, b2))
        | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
        | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
        | (Term::Sign(a1, b1), Term::Sign(a2, b2)) => {
            for s1 in unify_equational(a1, a2) {
                let nb1 = apply_subst(b1, &s1);
                let nb2 = apply_subst(b2, &s1);
                for s2 in unify_equational(&nb1, &nb2) {
                    push(compose_subst(&s1, &s2));
                }
            }
        }
        (Term::Hash(a1), Term::Hash(a2)) => {
            for s in unify_equational(a1, a2) {
                push(s);
            }
        }
        (Term::Kdf(args1), Term::Kdf(args2)) if args1.len() == args2.len() => {
            for s in unify_term_lists_eq(args1, args2) {
                push(s);
            }
        }
        (Term::App(fn1, args1), Term::App(fn2, args2))
            if fn1 == fn2 && args1.len() == args2.len() =>
        {
            for s in unify_term_lists_eq(args1, args2) {
                push(s);
            }
        }
        _ => {}
    }

    results
}

fn unify_term_lists_eq(xs: &[Term], ys: &[Term]) -> Vec<Subst> {
    let mut acc = vec![BTreeMap::new()];
    for (x, y) in xs.iter().zip(ys.iter()) {
        let mut next = Vec::new();
        for s in acc {
            let nx = apply_subst(x, &s);
            let ny = apply_subst(y, &s);
            for s2 in unify_equational(&nx, &ny) {
                next.push(compose_subst(&s, &s2));
            }
        }
        acc = next;
        if acc.is_empty() {
            break;
        }
    }
    acc
}

fn term_has_eq_ops(term: &Term) -> bool {
    match term {
        Term::DhExp(_, _) | Term::Xor(_, _) => true,
        Term::App(n, args) => n == "pair_e" || args.iter().any(term_has_eq_ops),
        Term::Hash(a) => term_has_eq_ops(a),
        Term::Pair(a, b) | Term::AEnc(a, b) | Term::SEnc(a, b) | Term::Sign(a, b) => {
            term_has_eq_ops(a) || term_has_eq_ops(b)
        }
        Term::Kdf(args) => args.iter().any(term_has_eq_ops),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn unify_xor_variants<F: FnMut(Subst)>(lhs: &Term, rhs: &Term, push: &mut F) {
    if let Term::Xor(a, b) = lhs {
        // Solving `Xor(Var(v), rest) = rhs` => `v = Xor(rest, rhs).normalize()`
        // Guard: only solve when `rest` is concrete (not a bare Var), preventing
        // infinite XOR expansion when matching `Xor(Var(x), Var(y))` against non-XOR terms.
        if let Term::Var(v) = a.as_ref() {
            if !matches!(b.as_ref(), Term::Var(_)) {
                let candidate = Term::xor((**b).clone(), rhs.clone()).normalize();
                if !candidate.contains_var(v) {
                    let mut s = BTreeMap::new();
                    s.insert(v.clone(), candidate);
                    push(s);
                }
            }
        }
        if let Term::Var(v) = b.as_ref() {
            if !matches!(a.as_ref(), Term::Var(_)) {
                let candidate = Term::xor((**a).clone(), rhs.clone()).normalize();
                if !candidate.contains_var(v) {
                    let mut s = BTreeMap::new();
                    s.insert(v.clone(), candidate);
                    push(s);
                }
            }
        }

        // Commutative matching `Xor(a, b)` against flattened `rhs` operands
        let mut rhs_ops = Vec::new();
        flatten_xor(rhs, &mut rhs_ops);
        if rhs_ops.len() >= 2 && rhs_ops.len() <= 4 {
            for i in 0..rhs_ops.len() {
                let mut rest = rhs_ops.clone();
                let picked = rest.remove(i);
                let rem = rebuild_xor(rest);
                if let Some(s) = unify_robinson_pairs(
                    vec![((**a).clone(), picked.clone()), ((**b).clone(), rem.clone())],
                    BTreeMap::new(),
                ) {
                    push(s);
                }
                if let Some(s) = unify_robinson_pairs(
                    vec![((**a).clone(), rem), ((**b).clone(), picked)],
                    BTreeMap::new(),
                ) {
                    push(s);
                }
            }
        }
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut items: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    permute_rec(&mut items, 0, &mut out);
    out
}

fn permute_rec(items: &mut [usize], start: usize, out: &mut Vec<Vec<usize>>) {
    if start == items.len() {
        out.push(items.to_vec());
        return;
    }
    for i in start..items.len() {
        items.swap(start, i);
        permute_rec(items, start + 1, out);
        items.swap(start, i);
    }
}

/// One-way matching: find substitution `subst` such that `apply_subst(pattern, subst) == target`
/// without binding variables in `target`.
fn match_term(pattern: &Term, target: &Term, subst: &mut Subst) -> bool {
    match (pattern, target) {
        (Term::Var(v), t) => {
            if let Some(existing) = subst.get(v) {
                existing == t
            } else {
                subst.insert(v.clone(), t.clone());
                true
            }
        }
        (Term::Fresh(n1, i1), Term::Fresh(n2, i2)) => n1 == n2 && i1 == i2,
        (Term::Pub(a), Term::Pub(b)) => a == b,
        (Term::Pair(a1, b1), Term::Pair(a2, b2))
        | (Term::AEnc(a1, b1), Term::AEnc(a2, b2))
        | (Term::SEnc(a1, b1), Term::SEnc(a2, b2))
        | (Term::Sign(a1, b1), Term::Sign(a2, b2))
        | (Term::DhExp(a1, b1), Term::DhExp(a2, b2))
        | (Term::Xor(a1, b1), Term::Xor(a2, b2)) => {
            match_term(a1, a2, subst) && match_term(b1, b2, subst)
        }
        (Term::Hash(a1), Term::Hash(a2)) => match_term(a1, a2, subst),
        (Term::Kdf(a1), Term::Kdf(a2)) if a1.len() == a2.len() => a1
            .iter()
            .zip(a2.iter())
            .all(|(x, y)| match_term(x, y, subst)),
        (Term::App(n1, a1), Term::App(n2, a2)) if n1 == n2 && a1.len() == a2.len() => a1
            .iter()
            .zip(a2.iter())
            .all(|(x, y)| match_term(x, y, subst)),
        _ => false,
    }
}

// ============================================================================
// 2. Engine A — Horn-Clause Resolution Engine (ProVerif-style)
// ============================================================================

/// Fact predicate in Horn-clause symbolic analysis.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HornFact {
    Attacker(Term),
    Event(String, Vec<Term>),
    Msg(String, Term),
    State(String, Vec<Term>),
}

impl HornFact {
    pub fn normalize(&self) -> Self {
        match self {
            HornFact::Attacker(t) => HornFact::Attacker(t.normalize()),
            HornFact::Event(name, args) => {
                HornFact::Event(name.clone(), args.iter().map(Term::normalize).collect())
            }
            HornFact::Msg(ch, t) => HornFact::Msg(ch.clone(), t.normalize()),
            HornFact::State(name, args) => {
                HornFact::State(name.clone(), args.iter().map(Term::normalize).collect())
            }
        }
    }

    pub fn apply_subst(&self, subst: &Subst) -> Self {
        match self {
            HornFact::Attacker(t) => HornFact::Attacker(apply_subst(t, subst)),
            HornFact::Event(name, args) => HornFact::Event(
                name.clone(),
                args.iter().map(|a| apply_subst(a, subst)).collect(),
            ),
            HornFact::Msg(ch, t) => HornFact::Msg(ch.clone(), apply_subst(t, subst)),
            HornFact::State(name, args) => HornFact::State(
                name.clone(),
                args.iter().map(|a| apply_subst(a, subst)).collect(),
            ),
        }
    }

    pub fn max_depth(&self) -> usize {
        match self {
            HornFact::Attacker(t) | HornFact::Msg(_, t) => t.depth(),
            HornFact::Event(_, args) | HornFact::State(_, args) => {
                args.iter().map(Term::depth).max().unwrap_or(0)
            }
        }
    }

    fn collect_vars_ordered(&self, out: &mut Vec<String>) {
        match self {
            HornFact::Attacker(t) | HornFact::Msg(_, t) => collect_term_vars_ordered(t, out),
            HornFact::Event(_, args) | HornFact::State(_, args) => {
                for a in args {
                    collect_term_vars_ordered(a, out);
                }
            }
        }
    }
}

impl fmt::Display for HornFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HornFact::Attacker(t) => write!(f, "Attacker({t})"),
            HornFact::Msg(ch, t) => write!(f, "Msg({ch}, {t})"),
            HornFact::Event(name, args) | HornFact::State(name, args) => {
                let prefix = if matches!(self, HornFact::Event(_, _)) {
                    "Event"
                } else {
                    "State"
                };
                write!(f, "{prefix}:{name}(")?;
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

fn collect_term_vars_ordered(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(v) => {
            if !out.contains(v) {
                out.push(v.clone());
            }
        }
        Term::Fresh(_, _) | Term::Pub(_) => {}
        Term::Hash(a) => collect_term_vars_ordered(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_term_vars_ordered(a, out);
            collect_term_vars_ordered(b, out);
        }
        Term::Kdf(args) | Term::App(_, args) => {
            for a in args {
                collect_term_vars_ordered(a, out);
            }
        }
    }
}

fn unify_horn_facts(f1: &HornFact, f2: &HornFact) -> Vec<Subst> {
    match (f1, f2) {
        (HornFact::Attacker(t1), HornFact::Attacker(t2)) => unify_equational(t1, t2),
        (HornFact::Msg(c1, t1), HornFact::Msg(c2, t2)) if c1 == c2 => unify_equational(t1, t2),
        (HornFact::Event(n1, a1), HornFact::Event(n2, a2))
        | (HornFact::State(n1, a1), HornFact::State(n2, a2))
            if n1 == n2 && a1.len() == a2.len() =>
        {
            unify_term_lists_eq(a1, a2)
        }
        _ => Vec::new(),
    }
}

fn match_horn_fact(pat: &HornFact, tgt: &HornFact, subst: &mut Subst) -> bool {
    match (pat, tgt) {
        (HornFact::Attacker(t1), HornFact::Attacker(t2)) => match_term(t1, t2, subst),
        (HornFact::Msg(c1, t1), HornFact::Msg(c2, t2)) if c1 == c2 => match_term(t1, t2, subst),
        (HornFact::Event(n1, a1), HornFact::Event(n2, a2))
        | (HornFact::State(n1, a1), HornFact::State(n2, a2))
            if n1 == n2 && a1.len() == a2.len() =>
        {
            a1.iter().zip(a2.iter()).all(|(x, y)| match_term(x, y, subst))
        }
        _ => false,
    }
}

/// Horn clause: `premises => conclusion`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HornClause {
    pub name: String,
    pub premises: Vec<HornFact>,
    pub conclusion: HornFact,
}

impl HornClause {
    pub fn new(name: impl Into<String>, premises: Vec<HornFact>, conclusion: HornFact) -> Self {
        Self {
            name: name.into(),
            premises,
            conclusion,
        }
    }

    pub fn fact(name: impl Into<String>, conclusion: HornFact) -> Self {
        Self::new(name, Vec::new(), conclusion)
    }
}

/// Resource limits for Horn-clause resolution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HornBudget {
    pub max_clauses: usize,
    pub max_steps: usize,
    pub max_depth: usize,
}

impl Default for HornBudget {
    fn default() -> Self {
        Self {
            max_clauses: 4096,
            max_steps: 20_000,
            max_depth: 12,
        }
    }
}

/// Single step in a reconstructed Horn-clause attack derivation tree.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivationStep {
    pub rule_name: String,
    pub premises: Vec<HornFact>,
    pub conclusion: HornFact,
}

/// Verdict returned by Engine A (Horn-clause resolution).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicVerdict {
    SecrecyVerified {
        clauses_explored: usize,
        steps: usize,
    },
    AttackFound {
        trace: Vec<DerivationStep>,
        derived_fact: HornFact,
    },
    BudgetExhausted {
        clauses_explored: usize,
        steps: usize,
        reason: String,
    },
}

/// Built-in Dolev–Yao intruder clauses covering pair/fst/snd, senc/sdec, aenc/adec,
/// pk, sign/verify, hash, dh_exp, xor, kdf, and bilinear pairing.
pub fn dolev_yao_horn_clauses() -> Vec<HornClause> {
    let x = Term::var("x");
    let y = Term::var("y");
    let z = Term::var("z");
    let m = Term::var("m");
    let k = Term::var("k");
    let sk = Term::var("sk");

    vec![
        HornClause::new(
            "dy_pair",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::pair(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_fst",
            vec![HornFact::Attacker(Term::pair(x.clone(), y.clone()))],
            HornFact::Attacker(x.clone()),
        ),
        HornClause::new(
            "dy_snd",
            vec![HornFact::Attacker(Term::pair(x.clone(), y.clone()))],
            HornFact::Attacker(y.clone()),
        ),
        HornClause::new(
            "dy_senc",
            vec![HornFact::Attacker(m.clone()), HornFact::Attacker(k.clone())],
            HornFact::Attacker(Term::senc(m.clone(), k.clone())),
        ),
        HornClause::new(
            "dy_sdec",
            vec![
                HornFact::Attacker(Term::senc(m.clone(), k.clone())),
                HornFact::Attacker(k.clone()),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_aenc",
            vec![HornFact::Attacker(m.clone()), HornFact::Attacker(k.clone())],
            HornFact::Attacker(Term::aenc(m.clone(), k.clone())),
        ),
        HornClause::new(
            "dy_adec",
            vec![
                HornFact::Attacker(Term::aenc(m.clone(), Term::pk(sk.clone()))),
                HornFact::Attacker(sk.clone()),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_pk",
            vec![HornFact::Attacker(sk.clone())],
            HornFact::Attacker(Term::pk(sk.clone())),
        ),
        HornClause::new(
            "dy_sign",
            vec![
                HornFact::Attacker(m.clone()),
                HornFact::Attacker(sk.clone()),
            ],
            HornFact::Attacker(Term::sign(m.clone(), sk.clone())),
        ),
        HornClause::new(
            "dy_verify",
            vec![
                HornFact::Attacker(Term::sign(m.clone(), sk.clone())),
                HornFact::Attacker(Term::pk(sk.clone())),
            ],
            HornFact::Attacker(m.clone()),
        ),
        HornClause::new(
            "dy_hash",
            vec![HornFact::Attacker(m.clone())],
            HornFact::Attacker(Term::hash(m.clone())),
        ),
        HornClause::new(
            "dy_dh_exp",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::dh_exp(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_xor",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::xor(x.clone(), y.clone())),
        ),
        HornClause::new(
            "dy_xor_cancel",
            vec![
                HornFact::Attacker(Term::xor(x.clone(), y.clone())),
                HornFact::Attacker(x.clone()),
            ],
            HornFact::Attacker(y.clone()),
        ),
        HornClause::new(
            "dy_kdf1",
            vec![HornFact::Attacker(x.clone())],
            HornFact::Attacker(Term::kdf(vec![x.clone()])),
        ),
        HornClause::new(
            "dy_kdf2",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::kdf(vec![x.clone(), y.clone()])),
        ),
        HornClause::new(
            "dy_kdf3",
            vec![
                HornFact::Attacker(x.clone()),
                HornFact::Attacker(y.clone()),
                HornFact::Attacker(z.clone()),
            ],
            HornFact::Attacker(Term::kdf(vec![x.clone(), y.clone(), z.clone()])),
        ),
        HornClause::new(
            "dy_pair_e",
            vec![HornFact::Attacker(x.clone()), HornFact::Attacker(y.clone())],
            HornFact::Attacker(Term::pair_e(x, y)),
        ),
    ]
}

#[derive(Debug, Clone)]
enum ClauseOrigin {
    Query,
    Base {
        rule_name: String,
    },
    Resolved {
        /// Index of the clause whose selected premise was resolved.
        target_clause: usize,
        /// Index of the saturated clause whose conclusion unified with the premise.
        source_clause: usize,
        /// Applied substitution mapping standardized-apart vars to unified terms.
        subst_on_target: Subst,
        subst_on_source: Subst,
        resolved_fact: HornFact,
    },
}

#[derive(Debug, Clone)]
struct InternalClause {
    id: usize,
    premises: Vec<HornFact>,
    conclusion: HornFact,
    depth: usize,
    origin: ClauseOrigin,
}

impl InternalClause {
    fn canonical_signature(&self) -> (Vec<HornFact>, HornFact) {
        let mut ordered_vars = Vec::new();
        self.conclusion.collect_vars_ordered(&mut ordered_vars);
        for p in &self.premises {
            p.collect_vars_ordered(&mut ordered_vars);
        }
        let mut rename = BTreeMap::new();
        for (i, v) in ordered_vars.into_iter().enumerate() {
            rename.insert(v, Term::Var(format!("_c{i}")));
        }
        let mut prems: Vec<HornFact> = self
            .premises
            .iter()
            .map(|p| p.apply_subst(&rename))
            .collect();
        prems.sort();
        prems.dedup();
        (prems, self.conclusion.apply_subst(&rename))
    }

    fn simplify(&mut self) {
        self.conclusion = self.conclusion.normalize();
        let mut clean = Vec::with_capacity(self.premises.len());
        for p in self.premises.drain(..) {
            let np = p.normalize();
            // Public constants are trivially known to the Dolev–Yao attacker.
            if matches!(&np, HornFact::Attacker(Term::Pub(_))) {
                continue;
            }
            if !clean.contains(&np) {
                clean.push(np);
            }
        }
        self.premises = clean;
    }

    fn is_tautology(&self) -> bool {
        self.premises.contains(&self.conclusion)
    }

    /// Blanchet's ordered selection function:
    /// Never select `Attacker(Var(_))`; prefer non-Attacker facts first, then structured `Attacker(t)`.
    fn select_premise(&self) -> Option<usize> {
        if let Some(i) = self
            .premises
            .iter()
            .position(|p| !matches!(p, HornFact::Attacker(_)))
        {
            return Some(i);
        }
        self.premises
            .iter()
            .position(|p| matches!(p, HornFact::Attacker(t) if !matches!(t, Term::Var(_))))
    }

    fn max_term_depth(&self) -> usize {
        self.premises
            .iter()
            .map(HornFact::max_depth)
            .chain(std::iter::once(self.conclusion.max_depth()))
            .max()
            .unwrap_or(0)
    }
}

/// Check if clause `a` subsumes clause `b` (i.e. `a σ` has same conclusion as `b`
/// and every premise of `a σ` appears in `b.premises`).
fn clause_subsumes(a: &InternalClause, b: &InternalClause) -> bool {
    if a.premises.len() > b.premises.len() {
        return false;
    }
    let mut subst = BTreeMap::new();
    if !match_horn_fact(&a.conclusion, &b.conclusion, &mut subst) {
        return false;
    }
    match_premises_subset(&a.premises, 0, &b.premises, &subst)
}

fn match_premises_subset(
    a_prems: &[HornFact],
    idx: usize,
    b_prems: &[HornFact],
    subst: &Subst,
) -> bool {
    if idx == a_prems.len() {
        return true;
    }
    for bp in b_prems {
        let mut next = subst.clone();
        if match_horn_fact(&a_prems[idx], bp, &mut next)
            && match_premises_subset(a_prems, idx + 1, b_prems, &next)
        {
            return true;
        }
    }
    false
}

fn rename_clause_vars(
    premises: &[HornFact],
    conclusion: &HornFact,
    prefix: &str,
) -> (Vec<HornFact>, HornFact, Subst) {
    let mut vars = Vec::new();
    conclusion.collect_vars_ordered(&mut vars);
    for p in premises {
        p.collect_vars_ordered(&mut vars);
    }
    let mut rename = BTreeMap::new();
    for (i, v) in vars.into_iter().enumerate() {
        rename.insert(v, Term::Var(format!("{prefix}_{i}")));
    }
    let np = premises.iter().map(|p| p.apply_subst(&rename)).collect();
    let nc = conclusion.apply_subst(&rename);
    (np, nc, rename)
}

/// Engine A: Verify secrecy via Blanchet/ProVerif-style ordered Horn-clause resolution
/// with subsumption pruning, safety budgets, and derivation-tree reconstruction.
pub fn verify_horn_secrecy(
    clauses: &[HornClause],
    secret_query: &HornFact,
    budget: &HornBudget,
) -> SymbolicVerdict {
    const GOAL_EVENT: &str = "__PROOFOVEN_QUERY_REACHED__";

    let mut all_input = dolev_yao_horn_clauses();

    // Dynamically add Kdf intruder constructor for any Kdf arity > 3 used in user clauses.
    let mut extra_kdf_arities = BTreeSet::new();
    for c in clauses {
        collect_kdf_arities_fact(&c.conclusion, &mut extra_kdf_arities);
        for p in &c.premises {
            collect_kdf_arities_fact(p, &mut extra_kdf_arities);
        }
    }
    collect_kdf_arities_fact(secret_query, &mut extra_kdf_arities);
    for arity in extra_kdf_arities {
        if arity > 3 {
            let vars: Vec<Term> = (0..arity).map(|i| Term::var(format!("k{i}"))).collect();
            let prems = vars.iter().cloned().map(HornFact::Attacker).collect();
            all_input.push(HornClause::new(
                format!("dy_kdf{arity}"),
                prems,
                HornFact::Attacker(Term::kdf(vars)),
            ));
        }
    }

    all_input.extend(clauses.iter().cloned());

    let mut store: Vec<InternalClause> = Vec::new();
    let mut saturated_ids: Vec<usize> = Vec::new();
    let mut selected_ids: Vec<usize> = Vec::new();
    let mut seen_sigs: BTreeSet<(Vec<HornFact>, HornFact)> = BTreeSet::new();
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut steps = 0usize;
    let mut depth_truncated = false;

    for raw in all_input {
        let mut ic = InternalClause {
            id: store.len(),
            premises: raw.premises,
            conclusion: raw.conclusion,
            depth: 0,
            origin: ClauseOrigin::Base {
                rule_name: raw.name,
            },
        };
        ic.simplify();
        if ic.is_tautology() {
            continue;
        }
        let sig = ic.canonical_signature();
        if seen_sigs.insert(sig) {
            let id = ic.id;
            store.push(ic);
            worklist.push_back(id);
        }
    }

    let mut query_ic = InternalClause {
        id: store.len(),
        premises: vec![secret_query.normalize()],
        conclusion: HornFact::Event(GOAL_EVENT.to_string(), Vec::new()),
        depth: 0,
        origin: ClauseOrigin::Query,
    };
    query_ic.simplify();
    if !query_ic.is_tautology() {
        let sig = query_ic.canonical_signature();
        if seen_sigs.insert(sig) {
            let id = query_ic.id;
            store.push(query_ic);
            worklist.push_back(id);
        }
    }

    while let Some(cid) = worklist.pop_front() {
        if steps >= budget.max_steps {
            return SymbolicVerdict::BudgetExhausted {
                clauses_explored: store.len(),
                steps,
                reason: format!("exceeded max_steps ({})", budget.max_steps),
            };
        }
        if store.len() >= budget.max_clauses {
            return SymbolicVerdict::BudgetExhausted {
                clauses_explored: store.len(),
                steps,
                reason: format!("exceeded max_clauses ({})", budget.max_clauses),
            };
        }

        let clause = store[cid].clone();
        let sel = clause.select_premise();

        if sel.is_none() {
            // Check if query goal was derived!
            if matches!(&clause.conclusion, HornFact::Event(n, a) if n == GOAL_EVENT && a.is_empty())
            {
                let (trace, derived_fact) =
                    reconstruct_horn_derivation(&store, cid, secret_query);
                return SymbolicVerdict::AttackFound {
                    trace,
                    derived_fact,
                };
            }

            // Subsumption check against already saturated clauses
            if saturated_ids
                .iter()
                .any(|&rid| clause_subsumes(&store[rid], &clause))
            {
                continue;
            }
            // Remove any previously saturated clauses subsumed by the newly saturated clause
            saturated_ids.retain(|&rid| !clause_subsumes(&clause, &store[rid]));
            saturated_ids.push(cid);

            // Resolve newly saturated clause against all clauses with a selected premise
            let targets = selected_ids.clone();
            for tid in targets {
                steps += 1;
                if steps >= budget.max_steps {
                    return SymbolicVerdict::BudgetExhausted {
                        clauses_explored: store.len(),
                        steps,
                        reason: format!("exceeded max_steps ({})", budget.max_steps),
                    };
                }
                let target_clause = store[tid].clone();
                if let Some(sel_idx) = target_clause.select_premise() {
                    let derived = resolve_pair(
                        &target_clause,
                        sel_idx,
                        &clause,
                        store.len(),
                        budget.max_depth,
                        &mut depth_truncated,
                    );
                    for mut nc in derived {
                        if store.len() >= budget.max_clauses {
                            return SymbolicVerdict::BudgetExhausted {
                                clauses_explored: store.len(),
                                steps,
                                reason: format!("exceeded max_clauses ({})", budget.max_clauses),
                            };
                        }
                        nc.simplify();
                        if nc.is_tautology() {
                            continue;
                        }
                        if nc.max_term_depth() > budget.max_depth {
                            depth_truncated = true;
                            continue;
                        }
                        let sig = nc.canonical_signature();
                        if seen_sigs.insert(sig) {
                            nc.id = store.len();
                            let nid = nc.id;
                            store.push(nc);
                            worklist.push_back(nid);
                        }
                    }
                }
            }
        } else {
            let sel_idx = sel.unwrap();
            // Subsumption check against existing selected clauses
            if selected_ids
                .iter()
                .any(|&sid| clause_subsumes(&store[sid], &clause))
            {
                continue;
            }
            selected_ids.push(cid);

            // Resolve selected premise against all currently saturated clauses
            let sources = saturated_ids.clone();
            for rid in sources {
                steps += 1;
                if steps >= budget.max_steps {
                    return SymbolicVerdict::BudgetExhausted {
                        clauses_explored: store.len(),
                        steps,
                        reason: format!("exceeded max_steps ({})", budget.max_steps),
                    };
                }
                let source_clause = store[rid].clone();
                let derived = resolve_pair(
                    &clause,
                    sel_idx,
                    &source_clause,
                    store.len(),
                    budget.max_depth,
                    &mut depth_truncated,
                );
                for mut nc in derived {
                    if store.len() >= budget.max_clauses {
                        return SymbolicVerdict::BudgetExhausted {
                            clauses_explored: store.len(),
                            steps,
                            reason: format!("exceeded max_clauses ({})", budget.max_clauses),
                        };
                    }
                    nc.simplify();
                    if nc.is_tautology() {
                        continue;
                    }
                    if nc.max_term_depth() > budget.max_depth {
                        depth_truncated = true;
                        continue;
                    }
                    let sig = nc.canonical_signature();
                    if seen_sigs.insert(sig) {
                        nc.id = store.len();
                        let nid = nc.id;
                        store.push(nc);
                        worklist.push_back(nid);
                    }
                }
            }
        }
    }

    if depth_truncated {
        return SymbolicVerdict::BudgetExhausted {
            clauses_explored: store.len(),
            steps,
            reason: format!("clauses pruned by max_depth ({})", budget.max_depth),
        };
    }

    SymbolicVerdict::SecrecyVerified {
        clauses_explored: store.len(),
        steps,
    }
}

fn collect_kdf_arities_fact(fact: &HornFact, out: &mut BTreeSet<usize>) {
    match fact {
        HornFact::Attacker(t) | HornFact::Msg(_, t) => collect_kdf_arities_term(t, out),
        HornFact::Event(_, args) | HornFact::State(_, args) => {
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
    }
}

fn collect_kdf_arities_term(term: &Term, out: &mut BTreeSet<usize>) {
    match term {
        Term::Kdf(args) => {
            out.insert(args.len());
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
        Term::Hash(a) => collect_kdf_arities_term(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_kdf_arities_term(a, out);
            collect_kdf_arities_term(b, out);
        }
        Term::App(_, args) => {
            for a in args {
                collect_kdf_arities_term(a, out);
            }
        }
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => {}
    }
}

fn resolve_pair(
    target: &InternalClause,
    sel_idx: usize,
    source: &InternalClause,
    next_id: usize,
    max_depth: usize,
    depth_truncated: &mut bool,
) -> Vec<InternalClause> {
    let new_depth = target.depth.max(source.depth) + 1;
    if new_depth > max_depth {
        *depth_truncated = true;
        return Vec::new();
    }

    let (t_prems, t_conc, t_ren) = rename_clause_vars(&target.premises, &target.conclusion, "L");
    let (s_prems, s_conc, s_ren) = rename_clause_vars(&source.premises, &source.conclusion, "R");

    let unifiers = unify_horn_facts(&t_prems[sel_idx], &s_conc);
    let mut out = Vec::new();
    for u in unifiers {
        let mut new_prems = Vec::with_capacity(t_prems.len() - 1 + s_prems.len());
        for p in &s_prems {
            new_prems.push(p.apply_subst(&u));
        }
        for (i, p) in t_prems.iter().enumerate() {
            if i != sel_idx {
                new_prems.push(p.apply_subst(&u));
            }
        }
        let new_conc = t_conc.apply_subst(&u);
        let resolved_fact = s_conc.apply_subst(&u);

        out.push(InternalClause {
            id: next_id + out.len(),
            premises: new_prems,
            conclusion: new_conc,
            depth: new_depth,
            origin: ClauseOrigin::Resolved {
                target_clause: target.id,
                source_clause: source.id,
                subst_on_target: compose_subst(&t_ren, &u),
                subst_on_source: compose_subst(&s_ren, &u),
                resolved_fact,
            },
        });
    }
    out
}

fn ground_free_vars(fact: &HornFact) -> Subst {
    let mut vars = Vec::new();
    fact.collect_vars_ordered(&mut vars);
    let mut s = BTreeMap::new();
    for (i, v) in vars.into_iter().enumerate() {
        s.insert(v, Term::Pub(format!("att_c{i}")));
    }
    s
}

fn reconstruct_horn_derivation(
    store: &[InternalClause],
    goal_id: usize,
    secret_query: &HornFact,
) -> (Vec<DerivationStep>, HornFact) {
    let mut steps = Vec::new();
    let mut seen_facts = BTreeSet::new();
    let goal = &store[goal_id];

    // Ground any remaining `Attacker(Var(v))` premises to attacker public constants.
    let mut grounding = BTreeMap::new();
    for (i, p) in goal.premises.iter().enumerate() {
        if let HornFact::Attacker(Term::Var(v)) = p {
            grounding.insert(v.clone(), Term::Pub(format!("att_c{i}")));
        }
    }

    let derived = collect_derivation_steps(store, goal_id, &grounding, &mut steps, &mut seen_facts)
        .unwrap_or_else(|| secret_query.normalize());

    // Synthetic query clauses have `ClauseOrigin::Query` and are never emitted into `steps`.
    (steps, derived)
}

fn collect_derivation_steps(
    store: &[InternalClause],
    cid: usize,
    inst: &Subst,
    out: &mut Vec<DerivationStep>,
    seen: &mut BTreeSet<HornFact>,
) -> Option<HornFact> {
    let clause = &store[cid];
    match &clause.origin {
        ClauseOrigin::Query => {
            let mut full_inst = inst.clone();
            let conc_partial = clause.conclusion.apply_subst(&full_inst);
            let extra = ground_free_vars(&conc_partial);
            full_inst = compose_subst(&full_inst, &extra);
            for p in &clause.premises {
                let pp = p.apply_subst(&full_inst);
                let ex = ground_free_vars(&pp);
                full_inst = compose_subst(&full_inst, &ex);
            }
            Some(clause.conclusion.apply_subst(&full_inst))
        }
        ClauseOrigin::Base { rule_name } => {
            let mut full_inst = inst.clone();
            let conc_partial = clause.conclusion.apply_subst(&full_inst);
            let extra = ground_free_vars(&conc_partial);
            full_inst = compose_subst(&full_inst, &extra);
            for p in &clause.premises {
                let pp = p.apply_subst(&full_inst);
                let ex = ground_free_vars(&pp);
                full_inst = compose_subst(&full_inst, &ex);
            }
            let prems: Vec<HornFact> = clause
                .premises
                .iter()
                .map(|p| p.apply_subst(&full_inst))
                .collect();
            let conc = clause.conclusion.apply_subst(&full_inst);
            if seen.insert(conc.clone()) {
                out.push(DerivationStep {
                    rule_name: rule_name.clone(),
                    premises: prems,
                    conclusion: conc.clone(),
                });
            }
            Some(conc)
        }
        ClauseOrigin::Resolved {
            target_clause,
            source_clause,
            subst_on_target,
            subst_on_source,
            resolved_fact,
        } => {
            let src_inst = compose_subst(subst_on_source, inst);
            let tgt_inst = compose_subst(subst_on_target, inst);
            let src_conc =
                collect_derivation_steps(store, *source_clause, &src_inst, out, seen);
            let tgt_conc =
                collect_derivation_steps(store, *target_clause, &tgt_inst, out, seen);

            // If target was the synthetic query clause, return the concrete resolved secret fact.
            if matches!(&store[*target_clause].origin, ClauseOrigin::Query) {
                return Some(resolved_fact.apply_subst(inst));
            }
            tgt_conc.or(src_conc)
        }
    }
}

// ============================================================================
// 3. Engine B — Stateful Multiset Rewriting (MSR) Engine (Tamarin-style)
// ============================================================================

/// Fact in a Tamarin-style Stateful Multiset Rewriting (MSR) protocol model.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MsrFact {
    /// Linear fresh randomness fact `Fr(t)` (consumed on firing or generated on demand).
    Fr(Term),
    /// Linear protocol state fact (strictly consumed when a rule fires).
    Linear(String, Vec<Term>),
    /// Persistent fact (e.g., long-term keys, public keys — preserved when matched).
    Persist(String, Vec<Term>),
    /// Network output fact (adds term to Dolev–Yao intruder knowledge).
    Out(Term),
    /// Network input fact (supplied/synthesized by active Dolev–Yao intruder).
    In(Term),
    /// Direct intruder knowledge fact `K(t)`.
    K(Term),
    /// Trace action label (e.g., `Secret`, `Commit`, `Running`, `Compromise`, `Heal`, `Revoke`).
    Action(String, Vec<Term>),
}

impl MsrFact {
    pub fn fr(t: Term) -> Self {
        MsrFact::Fr(t)
    }

    pub fn linear(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Linear(name.into(), args)
    }

    pub fn persist(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Persist(name.into(), args)
    }

    pub fn out(t: Term) -> Self {
        MsrFact::Out(t)
    }

    pub fn inp(t: Term) -> Self {
        MsrFact::In(t)
    }

    pub fn k(t: Term) -> Self {
        MsrFact::K(t)
    }

    pub fn action(name: impl Into<String>, args: Vec<Term>) -> Self {
        MsrFact::Action(name.into(), args)
    }

    pub fn apply_subst(&self, subst: &Subst) -> Self {
        match self {
            MsrFact::Fr(t) => MsrFact::Fr(apply_subst(t, subst)),
            MsrFact::Linear(n, args) => {
                MsrFact::Linear(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
            MsrFact::Persist(n, args) => {
                MsrFact::Persist(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
            MsrFact::Out(t) => MsrFact::Out(apply_subst(t, subst)),
            MsrFact::In(t) => MsrFact::In(apply_subst(t, subst)),
            MsrFact::K(t) => MsrFact::K(apply_subst(t, subst)),
            MsrFact::Action(n, args) => {
                MsrFact::Action(n.clone(), args.iter().map(|a| apply_subst(a, subst)).collect())
            }
        }
    }

    pub fn normalize(&self) -> Self {
        match self {
            MsrFact::Fr(t) => MsrFact::Fr(t.normalize()),
            MsrFact::Linear(n, args) => {
                MsrFact::Linear(n.clone(), args.iter().map(Term::normalize).collect())
            }
            MsrFact::Persist(n, args) => {
                MsrFact::Persist(n.clone(), args.iter().map(Term::normalize).collect())
            }
            MsrFact::Out(t) => MsrFact::Out(t.normalize()),
            MsrFact::In(t) => MsrFact::In(t.normalize()),
            MsrFact::K(t) => MsrFact::K(t.normalize()),
            MsrFact::Action(n, args) => {
                MsrFact::Action(n.clone(), args.iter().map(Term::normalize).collect())
            }
        }
    }
}

impl fmt::Display for MsrFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MsrFact::Fr(t) => write!(f, "Fr({t})"),
            MsrFact::Out(t) => write!(f, "Out({t})"),
            MsrFact::In(t) => write!(f, "In({t})"),
            MsrFact::K(t) => write!(f, "K({t})"),
            MsrFact::Linear(n, args) => write_fact_args(f, n, args),
            MsrFact::Persist(n, args) => {
                write!(f, "!")?;
                write_fact_args(f, n, args)
            }
            MsrFact::Action(n, args) => write_fact_args(f, n, args),
        }
    }
}

fn write_fact_args(f: &mut fmt::Formatter<'_>, name: &str, args: &[Term]) -> fmt::Result {
    write!(f, "{name}(")?;
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{a}")?;
    }
    write!(f, ")")
}

/// Stateful multiset rewriting rule: `[premises] --[actions]-> [conclusions]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrRule {
    pub name: String,
    pub premises: Vec<MsrFact>,
    pub actions: Vec<MsrFact>,
    pub conclusions: Vec<MsrFact>,
}

impl MsrRule {
    pub fn new(
        name: impl Into<String>,
        premises: Vec<MsrFact>,
        actions: Vec<MsrFact>,
        conclusions: Vec<MsrFact>,
    ) -> Self {
        Self {
            name: name.into(),
            premises,
            actions,
            conclusions,
        }
    }
}

/// Security trace properties verified over MSR execution traces.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TraceProperty {
    /// Every `Action(label, [secret, ..])` must remain non-derivable by the attacker.
    /// When `allow_compromise_before_heal` is true, secrets emitted while compromised
    /// (after a `Compromise` and before a `Heal`) are excluded.
    Secrecy {
        label: String,
        allow_compromise_before_heal: bool,
    },
    /// Every `Action(commit_event, [a, b, rest..])` must match a distinct earlier
    /// `Action(running_event, [b, a, rest..])` (strict 1-to-1 injectivity).
    /// For arity < 2, matches exact argument list.
    InjectiveAgreement {
        commit_event: String,
        running_event: String,
    },
    /// Every `Action(secret_event, [secret, ..])` emitted BEFORE any `compromise_event`
    /// must remain non-derivable by the attacker even if `compromise_event` fires later.
    ForwardSecrecy {
        secret_event: String,
        compromise_event: String,
    },
    /// Every `Action(secret_event, [secret, ..])` emitted AFTER a `heal_event` that followed
    /// a `compromise_event` (with no subsequent `compromise_event`) must remain non-derivable.
    PostCompromiseSecurity {
        secret_event: String,
        compromise_event: String,
        heal_event: String,
    },
    /// After `Action(revoke_event, [party, epoch, ..])`, `Action(decrypt_event, [party, epoch, ..])`
    /// for the revoked party at that epoch (or any later event for the same party) is forbidden.
    RevocationEnforced {
        revoke_event: String,
        decrypt_event: String,
    },
}

impl TraceProperty {
    pub fn label(&self) -> String {
        match self {
            TraceProperty::Secrecy { label, .. } => format!("Secrecy({label})"),
            TraceProperty::InjectiveAgreement {
                commit_event,
                running_event,
            } => format!("InjectiveAgreement({commit_event} => {running_event})"),
            TraceProperty::ForwardSecrecy {
                secret_event,
                compromise_event,
            } => format!("ForwardSecrecy({secret_event} / {compromise_event})"),
            TraceProperty::PostCompromiseSecurity {
                secret_event,
                compromise_event,
                heal_event,
            } => format!("PostCompromiseSecurity({secret_event} / {compromise_event} -> {heal_event})"),
            TraceProperty::RevocationEnforced {
                revoke_event,
                decrypt_event,
            } => format!("RevocationEnforced({revoke_event} !> {decrypt_event})"),
        }
    }
}

/// Initial state for an MSR protocol verification run.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct MsrInitialState {
    pub linear_facts: Vec<MsrFact>,
    pub persist_facts: Vec<MsrFact>,
    pub initial_knowledge: Vec<Term>,
}

/// Exploration budget for Engine B (MSR state-space search).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrBudget {
    pub max_states: usize,
    pub max_depth: usize,
    pub max_branching_per_rule: usize,
}

impl Default for MsrBudget {
    fn default() -> Self {
        Self {
            max_states: 5000,
            max_depth: 16,
            max_branching_per_rule: 64,
        }
    }
}

/// Single concrete step in a replayable MSR attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MsrTraceStep {
    pub rule_name: String,
    pub subst: Subst,
    pub consumed: Vec<MsrFact>,
    pub actions: Vec<MsrFact>,
    pub produced: Vec<MsrFact>,
}

/// Verdict returned by Engine B (Stateful Multiset Rewriting).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MsrVerdict {
    Verified {
        states_explored: usize,
        max_depth_reached: usize,
    },
    AttackFound {
        steps: Vec<MsrTraceStep>,
        property_violated: String,
        attacker_knowledge_witness: Option<Term>,
    },
    BudgetExhausted {
        states_explored: usize,
        reason: String,
    },
}

/// Close a Dolev–Yao intruder knowledge set under all destructor / analysis rules
/// (pair projection, symmetric/asymmetric decryption, signature opening, XOR cancellation)
/// modulo the equational theory.
pub fn close_intruder_knowledge(knowledge: &mut BTreeSet<Term>) {
    let _ = close_intruder_knowledge_bounded(knowledge, 32, 4096);
}

/// Bounded intruder knowledge closure that reports `Some(reason)` if it hits
/// the iteration cap or term cap before reaching a fixpoint.
fn close_intruder_knowledge_bounded(
    knowledge: &mut BTreeSet<Term>,
    max_iters: usize,
    max_terms: usize,
) -> Option<String> {
    // Normalize everything first
    let normalized: BTreeSet<Term> = knowledge.iter().map(Term::normalize).collect();
    *knowledge = normalized;
    let mut deriv_truncated = false;

    for iter in 0..max_iters {
        let snapshot: Vec<Term> = knowledge.iter().cloned().collect();
        let mut added = Vec::new();

        for term in &snapshot {
            match term {
                Term::Pair(a, b) => {
                    if !knowledge.contains(a.as_ref()) {
                        added.push((**a).clone());
                    }
                    if !knowledge.contains(b.as_ref()) {
                        added.push((**b).clone());
                    }
                }
                Term::SEnc(m, k) => {
                    if attacker_can_derive_tracked(knowledge, k, &mut deriv_truncated)
                        && !knowledge.contains(m.as_ref())
                    {
                        added.push((**m).clone());
                    }
                }
                Term::AEnc(m, pk_term) => {
                    if let Term::App(name, args) = pk_term.as_ref() {
                        if name == "pk"
                            && args.len() == 1
                            && attacker_can_derive_tracked(
                                knowledge,
                                &args[0],
                                &mut deriv_truncated,
                            )
                            && !knowledge.contains(m.as_ref())
                        {
                            added.push((**m).clone());
                        }
                    }
                }
                Term::Sign(m, _) => {
                    if !knowledge.contains(m.as_ref()) {
                        added.push((**m).clone());
                    }
                }
                Term::Xor(_, _) => {
                    let mut ops = Vec::new();
                    flatten_xor(term, &mut ops);
                    if ops.len() >= 2 {
                        for i in 0..ops.len() {
                            let all_others_known = ops.iter().enumerate().all(|(j, op)| {
                                j == i
                                    || attacker_can_derive_tracked(
                                        knowledge,
                                        op,
                                        &mut deriv_truncated,
                                    )
                            });
                            if all_others_known && !knowledge.contains(&ops[i]) {
                                added.push(ops[i].clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Pairwise XOR cancellation between two known XOR terms that yields a strictly smaller term
        let xor_terms: Vec<&Term> = snapshot
            .iter()
            .filter(|t| matches!(t, Term::Xor(_, _)))
            .collect();
        for i in 0..xor_terms.len() {
            for j in (i + 1)..xor_terms.len() {
                let combined = Term::xor(xor_terms[i].clone(), xor_terms[j].clone()).normalize();
                if combined.size() < xor_terms[i].size().max(xor_terms[j].size())
                    && !knowledge.contains(&combined)
                {
                    added.push(combined);
                }
            }
        }

        if added.is_empty() {
            return deriv_truncated
                .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string());
        }
        let mut inserted_any = false;
        for t in added {
            let nt = t.normalize();
            if !knowledge.contains(&nt) {
                if knowledge.len() >= max_terms {
                    return Some(format!(
                        "intruder knowledge closure hit term cap ({max_terms})"
                    ));
                }
                knowledge.insert(nt);
                inserted_any = true;
            }
        }
        if !inserted_any {
            return deriv_truncated
                .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string());
        }
        if iter + 1 == max_iters {
            return Some(format!(
                "intruder knowledge closure hit iteration cap ({max_iters})"
            ));
        }
    }
    deriv_truncated
        .then(|| "intruder derivation fuel cap (12) reached during knowledge closure".to_string())
}

/// Decide whether the Dolev–Yao intruder can synthesize `target` from closed knowledge `K`,
/// modulo DH commutativity, XOR cancellation, pairing bilinearity, and standard constructors.
pub fn attacker_can_derive(knowledge: &BTreeSet<Term>, target: &Term) -> bool {
    let mut visited = BTreeSet::new();
    let mut _truncated = false;
    can_derive_rec(knowledge, &target.normalize(), 12, &mut visited, &mut _truncated)
}

fn attacker_can_derive_tracked(
    knowledge: &BTreeSet<Term>,
    target: &Term,
    truncated: &mut bool,
) -> bool {
    let mut visited = BTreeSet::new();
    let mut local_trunc = false;
    let ok = can_derive_rec(
        knowledge,
        &target.normalize(),
        12,
        &mut visited,
        &mut local_trunc,
    );
    if !ok && local_trunc {
        *truncated = true;
    }
    ok
}

fn term_is_constructible_compound(term: &Term) -> bool {
    match term {
        Term::Pair(_, _)
        | Term::SEnc(_, _)
        | Term::AEnc(_, _)
        | Term::Sign(_, _)
        | Term::Hash(_)
        | Term::Kdf(_)
        | Term::DhExp(_, _)
        | Term::Xor(_, _) => true,
        Term::App(name, _) => matches!(
            name.as_str(),
            "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac" | "tuple"
        ),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn can_derive_rec(
    knowledge: &BTreeSet<Term>,
    target: &Term,
    fuel: usize,
    visited: &mut BTreeSet<Term>,
    truncated: &mut bool,
) -> bool {
    if knowledge.contains(target) {
        return true;
    }
    if matches!(target, Term::Pub(_)) {
        return true;
    }
    if fuel == 0 {
        if term_is_constructible_compound(target) {
            *truncated = true;
        }
        return false;
    }
    if !visited.insert(target.clone()) {
        return false;
    }

    let ok = match target {
        Term::Var(_) | Term::Fresh(_, _) => false,
        Term::Pub(_) => true,
        Term::Pair(a, b)
        | Term::SEnc(a, b)
        | Term::AEnc(a, b)
        | Term::Sign(a, b) => {
            can_derive_rec(knowledge, a, fuel - 1, visited, truncated)
                && can_derive_rec(knowledge, b, fuel - 1, visited, truncated)
        }
        Term::Hash(a) => can_derive_rec(knowledge, a, fuel - 1, visited, truncated),
        Term::Kdf(args) => args
            .iter()
            .all(|a| can_derive_rec(knowledge, a, fuel - 1, visited, truncated)),
        Term::App(name, args) => {
            if matches!(
                name.as_str(),
                "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac" | "tuple"
            ) {
                args.iter()
                    .all(|a| can_derive_rec(knowledge, a, fuel - 1, visited, truncated))
            } else {
                false
            }
        }
        Term::DhExp(_, _) => {
            let (root, exps) = flatten_dh(target);
            // Direct construction from root + all exponents
            if can_derive_rec(knowledge, &root, fuel - 1, visited, truncated)
                && exps
                    .iter()
                    .all(|e| can_derive_rec(knowledge, e, fuel - 1, visited, truncated))
            {
                true
            } else if exps.len() <= 6 {
                // Commutative DH subset check: if `root^{subset} ∈ K` and all remaining
                // exponents in `exps \ subset` are derivable, attacker can raise to them!
                let n = exps.len();
                let mut found = false;
                for mask in 1usize..((1usize << n) - 1) {
                    let mut sub = Vec::new();
                    let mut rest = Vec::new();
                    for (i, e) in exps.iter().enumerate() {
                        if (mask & (1 << i)) != 0 {
                            sub.push(e.clone());
                        } else {
                            rest.push(e.clone());
                        }
                    }
                    let partial = rebuild_dh(root.clone(), sub);
                    if (knowledge.contains(&partial)
                        || (matches!(&root, Term::App(n, _) if n == "pair_e")
                            && can_derive_rec(knowledge, &partial, fuel - 1, visited, truncated)))
                        && rest
                            .iter()
                            .all(|e| can_derive_rec(knowledge, e, fuel - 1, visited, truncated))
                    {
                        found = true;
                        break;
                    }
                }
                found
            } else {
                *truncated = true;
                false
            }
        }
        Term::Xor(_, _) => {
            let mut ops = Vec::new();
            flatten_xor(target, &mut ops);
            if ops
                .iter()
                .all(|o| can_derive_rec(knowledge, o, fuel - 1, visited, truncated))
            {
                true
            } else {
                // Check if XORing with a known term cancels down to a derivable term
                knowledge.iter().any(|k_term| {
                    if matches!(k_term, Term::Xor(_, _)) {
                        let residual = Term::xor(target.clone(), k_term.clone()).normalize();
                        residual.size() < target.size()
                            && can_derive_rec(knowledge, &residual, fuel - 1, visited, truncated)
                    } else {
                        false
                    }
                })
            }
        }
    };

    visited.remove(target);
    ok
}

#[derive(Debug, Clone)]
struct MsrState {
    linear_facts: BTreeMap<MsrFact, usize>,
    persist_facts: BTreeSet<MsrFact>,
    knowledge: BTreeSet<Term>,
    actions: Vec<MsrFact>,
    trace: Vec<MsrTraceStep>,
    rule_counts: BTreeMap<String, u32>,
}

impl MsrState {
    fn fingerprint(&self, properties: &[TraceProperty]) -> StateFingerprint {
        let mut relevant_events: BTreeSet<&str> = BTreeSet::new();
        let mut order_sensitive = false;
        for prop in properties {
            match prop {
                TraceProperty::Secrecy { label, .. } => {
                    relevant_events.insert(label.as_str());
                    relevant_events.insert("Compromise");
                    relevant_events.insert("Heal");
                }
                TraceProperty::InjectiveAgreement {
                    commit_event,
                    running_event,
                } => {
                    relevant_events.insert(commit_event.as_str());
                    relevant_events.insert(running_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::ForwardSecrecy {
                    secret_event,
                    compromise_event,
                } => {
                    relevant_events.insert(secret_event.as_str());
                    relevant_events.insert(compromise_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::PostCompromiseSecurity {
                    secret_event,
                    compromise_event,
                    heal_event,
                } => {
                    relevant_events.insert(secret_event.as_str());
                    relevant_events.insert(compromise_event.as_str());
                    relevant_events.insert(heal_event.as_str());
                    order_sensitive = true;
                }
                TraceProperty::RevocationEnforced {
                    revoke_event,
                    decrypt_event,
                } => {
                    relevant_events.insert(revoke_event.as_str());
                    relevant_events.insert(decrypt_event.as_str());
                    order_sensitive = true;
                }
            }
        }
        let action_summary: Vec<MsrFact> = if order_sensitive {
            self.actions
                .iter()
                .filter(|a| matches!(a, MsrFact::Action(n, _) if relevant_events.contains(n.as_str())))
                .cloned()
                .collect()
        } else {
            let set: BTreeSet<MsrFact> = self
                .actions
                .iter()
                .filter(|a| matches!(a, MsrFact::Action(n, _) if relevant_events.contains(n.as_str())))
                .cloned()
                .collect();
            set.into_iter().collect()
        };

        StateFingerprint {
            linear_facts: self.linear_facts.clone(),
            persist_facts: self.persist_facts.clone(),
            knowledge: self.knowledge.clone(),
            action_summary,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct StateFingerprint {
    linear_facts: BTreeMap<MsrFact, usize>,
    persist_facts: BTreeSet<MsrFact>,
    knowledge: BTreeSet<Term>,
    action_summary: Vec<MsrFact>,
}

/// Engine B: Verify security trace properties of a Stateful Multiset Rewriting (MSR)
/// protocol model via BFS state-space exploration with linear-fact consumption,
/// active Dolev–Yao message synthesis, and equational intruder knowledge closure.
pub fn verify_msr_protocol(
    initial: &MsrInitialState,
    rules: &[MsrRule],
    properties: &[TraceProperty],
    budget: &MsrBudget,
) -> MsrVerdict {
    let mut init_linear: BTreeMap<MsrFact, usize> = BTreeMap::new();
    for f in &initial.linear_facts {
        let nf = f.normalize();
        *init_linear.entry(nf).or_insert(0) += 1;
    }
    let mut init_persist: BTreeSet<MsrFact> = initial
        .persist_facts
        .iter()
        .map(MsrFact::normalize)
        .collect();
    let mut init_knowledge: BTreeSet<Term> = initial
        .initial_knowledge
        .iter()
        .map(Term::normalize)
        .collect();

    // Collect public constants mentioned in rules/initial state so the intruder knows them.
    let uses_dh = rules.iter().any(rule_uses_dh)
        || initial.initial_knowledge.iter().any(term_uses_dh);
    collect_public_atoms_initial(initial, &mut init_knowledge);
    for r in rules {
        collect_public_atoms_rule(r, &mut init_knowledge);
    }
    // Always provide the intruder with an active attacker identity/value and DH exponent if needed.
    if uses_dh {
        init_knowledge.insert(Term::generator());
        init_knowledge.insert(Term::pub_const("att_e"));
    }
    let mut truncated = false;
    let mut truncation_reason: Option<String> = None;
    if let Some(reason) = close_intruder_knowledge_bounded(&mut init_knowledge, 32, 4096) {
        truncated = true;
        truncation_reason.get_or_insert(reason);
    }

    // Move any Persist facts accidentally placed in linear_facts into persist_facts
    let misplaced: Vec<MsrFact> = init_linear
        .keys()
        .filter(|f| matches!(f, MsrFact::Persist(_, _)))
        .cloned()
        .collect();
    for f in misplaced {
        init_linear.remove(&f);
        init_persist.insert(f);
    }

    let root = MsrState {
        linear_facts: init_linear,
        persist_facts: init_persist,
        knowledge: init_knowledge,
        actions: Vec::new(),
        trace: Vec::new(),
        rule_counts: BTreeMap::new(),
    };

    let mut deriv_truncated: Option<String> = None;
    if let Some((prop_name, witness)) = check_properties(&root, properties, &mut deriv_truncated) {
        return MsrVerdict::AttackFound {
            steps: Vec::new(),
            property_violated: prop_name,
            attacker_knowledge_witness: witness,
        };
    }
    if let Some(reason) = deriv_truncated.take() {
        truncated = true;
        truncation_reason.get_or_insert(reason);
    }

    let mut visited: BTreeSet<StateFingerprint> = BTreeSet::new();
    visited.insert(root.fingerprint(properties));

    let mut queue: VecDeque<MsrState> = VecDeque::new();
    queue.push_back(root);

    let mut states_explored = 0usize;
    let mut max_depth_reached = 0usize;
    let mut emitted_labels: BTreeSet<String> = BTreeSet::new();

    while let Some(state) = queue.pop_front() {
        states_explored += 1;
        let depth = state.trace.len();
        if depth > max_depth_reached {
            max_depth_reached = depth;
        }
        if states_explored > budget.max_states {
            return MsrVerdict::BudgetExhausted {
                states_explored,
                reason: format!("exceeded max_states ({})", budget.max_states),
            };
        }
        if depth >= budget.max_depth {
            if !truncated {
                let (top_pool, nested_pool) = build_intruder_synth_pools(&state.knowledge, uses_dh);
                for rule in rules {
                    let mut probe_trunc = false;
                    let firings = find_rule_firings_tracked(
                        &state,
                        rule,
                        &top_pool,
                        &nested_pool,
                        1,
                        &mut probe_trunc,
                    );
                    if !firings.is_empty() || probe_trunc {
                        truncated = true;
                        truncation_reason.get_or_insert_with(|| {
                            format!(
                                "search depth cap ({}) reached with unexplored rule firings",
                                budget.max_depth
                            )
                        });
                        break;
                    }
                }
            }
            continue;
        }

        // Build candidate intruder atoms/terms for bare variable synthesis in `In(Var(_))`
        let (top_pool, nested_pool) = build_intruder_synth_pools(&state.knowledge, uses_dh);

        for rule in rules {
            let mut branch_truncated = false;
            let mut synth_depth_truncated = false;
            let firings = find_rule_firings_tracked_with_synth(
                &state,
                rule,
                &top_pool,
                &nested_pool,
                budget.max_branching_per_rule,
                &mut branch_truncated,
                &mut synth_depth_truncated,
            );
            if synth_depth_truncated {
                truncated = true;
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "rule `{}` hit synthesis depth/derivation fuel cap",
                        rule.name
                    )
                });
            }
            if branch_truncated {
                truncated = true;
                truncation_reason.get_or_insert_with(|| {
                    format!(
                        "rule `{}` exceeded max_branching_per_rule ({})",
                        rule.name, budget.max_branching_per_rule
                    )
                });
            }
            for (subst, consumed, next_linear) in firings {
                let mut next_state = MsrState {
                    linear_facts: next_linear,
                    persist_facts: state.persist_facts.clone(),
                    knowledge: state.knowledge.clone(),
                    actions: state.actions.clone(),
                    trace: state.trace.clone(),
                    rule_counts: state.rule_counts.clone(),
                };
                *next_state
                    .rule_counts
                    .entry(rule.name.clone())
                    .or_insert(0) += 1;

                let mut step_actions = Vec::with_capacity(rule.actions.len());
                for act in &rule.actions {
                    let ga = act.apply_subst(&subst);
                    if let MsrFact::Action(ref aname, _) = ga {
                        emitted_labels.insert(aname.clone());
                    }
                    next_state.actions.push(ga.clone());
                    step_actions.push(ga);
                }

                let mut produced = Vec::with_capacity(rule.conclusions.len());
                let mut knowledge_changed = false;
                for conc in &rule.conclusions {
                    let gc = conc.apply_subst(&subst);
                    produced.push(gc.clone());
                    match gc {
                        MsrFact::Linear(_, _) | MsrFact::Fr(_) => {
                            *next_state.linear_facts.entry(gc).or_insert(0) += 1;
                        }
                        MsrFact::Persist(_, _) => {
                            next_state.persist_facts.insert(gc);
                        }
                        MsrFact::Out(t) | MsrFact::K(t) => {
                            if next_state.knowledge.insert(t.normalize()) {
                                knowledge_changed = true;
                            }
                        }
                        MsrFact::Action(ref aname, _) => {
                            emitted_labels.insert(aname.clone());
                            next_state.actions.push(gc);
                        }
                        MsrFact::In(_) => {}
                    }
                }

                if knowledge_changed {
                    if let Some(reason) =
                        close_intruder_knowledge_bounded(&mut next_state.knowledge, 32, 4096)
                    {
                        truncated = true;
                        truncation_reason.get_or_insert(reason);
                    }
                }

                next_state.trace.push(MsrTraceStep {
                    rule_name: rule.name.clone(),
                    subst,
                    consumed,
                    actions: step_actions,
                    produced,
                });

                let mut step_deriv_trunc: Option<String> = None;
                if let Some((prop_name, witness)) =
                    check_properties(&next_state, properties, &mut step_deriv_trunc)
                {
                    return MsrVerdict::AttackFound {
                        steps: next_state.trace,
                        property_violated: prop_name,
                        attacker_knowledge_witness: witness,
                    };
                }
                if let Some(reason) = step_deriv_trunc {
                    truncated = true;
                    truncation_reason.get_or_insert(reason);
                }

                let fp = next_state.fingerprint(properties);
                if visited.insert(fp) {
                    queue.push_back(next_state);
                }
            }
        }
    }

    if truncated {
        return MsrVerdict::BudgetExhausted {
            states_explored,
            reason: truncation_reason
                .unwrap_or_else(|| "symbolic state-space exploration was truncated".to_string()),
        };
    }

    if properties.is_empty() {
        return MsrVerdict::BudgetExhausted {
            states_explored,
            reason: "vacuous obligation: no security properties specified".to_string(),
        };
    }
    for prop in properties {
        if let TraceProperty::Secrecy { label, .. } = prop {
            if !emitted_labels.contains(label) {
                return MsrVerdict::BudgetExhausted {
                    states_explored,
                    reason: format!(
                        "vacuous obligation: no reachable rule emitted Action({label}, ...)"
                    ),
                };
            }
        }
    }

    MsrVerdict::Verified {
        states_explored,
        max_depth_reached,
    }
}

fn rule_uses_dh(rule: &MsrRule) -> bool {
    rule.premises
        .iter()
        .chain(rule.actions.iter())
        .chain(rule.conclusions.iter())
        .any(fact_uses_dh)
}

fn fact_uses_dh(fact: &MsrFact) -> bool {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => term_uses_dh(t),
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            args.iter().any(term_uses_dh)
        }
    }
}

fn term_uses_dh(term: &Term) -> bool {
    match term {
        Term::DhExp(_, _) => true,
        Term::Hash(a) => term_uses_dh(a),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::Xor(a, b) => term_uses_dh(a) || term_uses_dh(b),
        Term::Kdf(args) | Term::App(_, args) => args.iter().any(term_uses_dh),
        Term::Var(_) | Term::Fresh(_, _) | Term::Pub(_) => false,
    }
}

fn collect_public_atoms_initial(init: &MsrInitialState, out: &mut BTreeSet<Term>) {
    for f in init.linear_facts.iter().chain(init.persist_facts.iter()) {
        collect_public_atoms_fact(f, out);
    }
    for t in &init.initial_knowledge {
        collect_public_atoms_term(t, out);
    }
}

fn collect_public_atoms_rule(rule: &MsrRule, out: &mut BTreeSet<Term>) {
    for f in rule
        .premises
        .iter()
        .chain(rule.actions.iter())
        .chain(rule.conclusions.iter())
    {
        collect_public_atoms_fact(f, out);
    }
}

fn collect_public_atoms_fact(fact: &MsrFact, out: &mut BTreeSet<Term>) {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => {
            collect_public_atoms_term(t, out);
        }
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            for a in args {
                collect_public_atoms_term(a, out);
            }
        }
    }
}

fn collect_public_atoms_term(term: &Term, out: &mut BTreeSet<Term>) {
    match term {
        Term::Pub(_) => {
            out.insert(term.clone());
        }
        Term::Hash(a) => collect_public_atoms_term(a, out),
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            collect_public_atoms_term(a, out);
            collect_public_atoms_term(b, out);
        }
        Term::Kdf(args) | Term::App(_, args) => {
            for a in args {
                collect_public_atoms_term(a, out);
            }
        }
        Term::Var(_) | Term::Fresh(_, _) => {}
    }
}

fn build_intruder_synth_pools(
    knowledge: &BTreeSet<Term>,
    uses_dh: bool,
) -> (Vec<Term>, Vec<Term>) {
    let mut nested = Vec::new();
    let mut nested_seen = BTreeSet::new();

    // 1. Prioritize active DH MITM share `g^att_e` when protocol uses DH
    if uses_dh {
        let att_dh = Term::dh_exp(Term::generator(), Term::pub_const("att_e")).normalize();
        if nested_seen.insert(att_dh.clone()) {
            nested.push(att_dh);
        }
    }
    // 2. All leaked/known fresh nonces & keys in `K`
    for t in knowledge {
        if matches!(t, Term::Fresh(_, _)) && nested_seen.insert(t.clone()) {
            nested.push(t.clone());
        }
    }
    // 3. All known DH public shares in `K`
    for t in knowledge {
        if matches!(t, Term::DhExp(_, _)) && nested_seen.insert(t.clone()) {
            nested.push(t.clone());
        }
    }
    // 4. Representative attacker-chosen public value (symmetry-reduced for interchangeable Pubs)
    let att_val = Term::pub_const("att_val");
    if nested_seen.insert(att_val.clone()) {
        nested.push(att_val);
    }

    // Top-level pool additionally includes known public keys & opaque blobs (ciphertexts/hashes/kdfs)
    let mut top = nested.clone();
    let mut top_seen = nested_seen;
    for t in knowledge {
        if matches!(
            t,
            Term::App(_, _)
                | Term::AEnc(_, _)
                | Term::SEnc(_, _)
                | Term::Sign(_, _)
                | Term::Hash(_)
                | Term::Kdf(_)
        ) && top_seen.insert(t.clone())
        {
            top.push(t.clone());
        }
    }

    (top, nested)
}

/// Find all valid ground firings of `rule` in `state`, enforcing strict linear-fact consumption
/// and Dolev–Yao pattern-guided intruder message synthesis for `In(...)` / `K(...)`.
fn find_rule_firings_tracked(
    state: &MsrState,
    rule: &MsrRule,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
) -> Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)> {
    let mut synth_truncated = false;
    let out = find_rule_firings_tracked_with_synth(
        state,
        rule,
        top_pool,
        nested_pool,
        limit,
        truncated,
        &mut synth_truncated,
    );
    if synth_truncated {
        *truncated = true;
    }
    out
}

fn find_rule_firings_tracked_with_synth(
    state: &MsrState,
    rule: &MsrRule,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
    synth_truncated: &mut bool,
) -> Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)> {
    // Order premises for maximal pruning: Linear -> Persist -> Fr -> In/K
    let mut linear_prems = Vec::new();
    let mut persist_prems = Vec::new();
    let mut fr_prems = Vec::new();
    let mut net_prems = Vec::new();

    for p in &rule.premises {
        match p {
            MsrFact::Linear(_, _) => linear_prems.push(p.clone()),
            MsrFact::Persist(_, _) => persist_prems.push(p.clone()),
            MsrFact::Fr(_) => fr_prems.push(p.clone()),
            MsrFact::In(_) | MsrFact::K(_) => net_prems.push(p.clone()),
            MsrFact::Out(_) | MsrFact::Action(_, _) => {}
        }
    }

    let ordered: Vec<MsrFact> = linear_prems
        .into_iter()
        .chain(persist_prems)
        .chain(fr_prems)
        .chain(net_prems)
        .collect();

    let fire_idx = *state.rule_counts.get(&rule.name).unwrap_or(&0);
    let mut out = Vec::new();
    match_rule_premises_rec(
        state,
        &rule.name,
        fire_idx,
        &ordered,
        0,
        BTreeMap::new(),
        state.linear_facts.clone(),
        Vec::new(),
        top_pool,
        nested_pool,
        limit,
        truncated,
        synth_truncated,
        &mut out,
    );
    out
}

#[allow(clippy::too_many_arguments)]
fn match_rule_premises_rec(
    state: &MsrState,
    rule_name: &str,
    fire_idx: u32,
    premises: &[MsrFact],
    idx: usize,
    subst: Subst,
    rem_linear: BTreeMap<MsrFact, usize>,
    consumed: Vec<MsrFact>,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
    synth_truncated: &mut bool,
    out: &mut Vec<(Subst, Vec<MsrFact>, BTreeMap<MsrFact, usize>)>,
) {
    if *truncated {
        return;
    }
    if idx == premises.len() {
        if out.len() >= limit {
            *truncated = true;
            return;
        }
        out.push((subst, consumed, rem_linear));
        return;
    }

    let prem = premises[idx].apply_subst(&subst);
    match prem {
        MsrFact::Linear(ref pname, ref pargs) => {
            let candidates: Vec<MsrFact> = rem_linear
                .iter()
                .filter_map(|(f, &count)| {
                    if count > 0 {
                        if let MsrFact::Linear(fn_name, fargs) = f {
                            if fn_name == pname && fargs.len() == pargs.len() {
                                return Some(f.clone());
                            }
                        }
                    }
                    None
                })
                .collect();

            for cand in candidates {
                if let MsrFact::Linear(_, cargs) = &cand {
                    for u in unify_term_lists_eq(pargs, cargs) {
                        let next_subst = compose_subst(&subst, &u);
                        let mut next_linear = rem_linear.clone();
                        if let Some(c) = next_linear.get_mut(&cand) {
                            *c -= 1;
                            if *c == 0 {
                                next_linear.remove(&cand);
                            }
                        }
                        let mut next_consumed = consumed.clone();
                        next_consumed.push(cand.clone());
                        match_rule_premises_rec(
                            state,
                            rule_name,
                            fire_idx,
                            premises,
                            idx + 1,
                            next_subst,
                            next_linear,
                            next_consumed,
                            top_pool,
                            nested_pool,
                            limit,
                            truncated,
                            synth_truncated,
                            out,
                        );
                        if *truncated {
                            return;
                        }
                    }
                }
            }
        }
        MsrFact::Persist(ref pname, ref pargs) => {
            for cand in &state.persist_facts {
                if let MsrFact::Persist(fn_name, cargs) = cand {
                    if fn_name == pname && cargs.len() == pargs.len() {
                        for u in unify_term_lists_eq(pargs, cargs) {
                            let next_subst = compose_subst(&subst, &u);
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                next_subst,
                                rem_linear.clone(),
                                consumed.clone(),
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            }
        }
        MsrFact::Fr(ref term) => {
            // Check if explicit linear `Fr` tokens exist in state; if so consume them,
            // otherwise instantiate `Fr(Var(v))` deterministically as a fresh term.
            let explicit_frs: Vec<MsrFact> = rem_linear
                .iter()
                .filter_map(|(f, &count)| {
                    if count > 0 && matches!(f, MsrFact::Fr(_)) {
                        Some(f.clone())
                    } else {
                        None
                    }
                })
                .collect();

            if !explicit_frs.is_empty() && !matches!(term, Term::Var(_)) {
                for cand in explicit_frs {
                    if let MsrFact::Fr(ct) = &cand {
                        for u in unify_equational(term, ct) {
                            let next_subst = compose_subst(&subst, &u);
                            let mut next_linear = rem_linear.clone();
                            if let Some(c) = next_linear.get_mut(&cand) {
                                *c -= 1;
                                if *c == 0 {
                                    next_linear.remove(&cand);
                                }
                            }
                            let mut next_consumed = consumed.clone();
                            next_consumed.push(cand.clone());
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                next_subst,
                                next_linear,
                                next_consumed,
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            } else if let Term::Var(v) = term {
                let fresh = Term::Fresh(format!("{rule_name}_{v}"), fire_idx);
                let mut single = BTreeMap::new();
                single.insert(v.clone(), fresh.clone());
                let next_subst = compose_subst(&subst, &single);
                let mut next_consumed = consumed.clone();
                next_consumed.push(MsrFact::Fr(fresh));
                match_rule_premises_rec(
                    state,
                    rule_name,
                    fire_idx,
                    premises,
                    idx + 1,
                    next_subst,
                    rem_linear,
                    next_consumed,
                    top_pool,
                    nested_pool,
                    limit,
                    truncated,
                    synth_truncated,
                    out,
                );
            } else {
                // Ground Fr fact not present in explicit linear facts: only match if present
                for cand in explicit_frs {
                    if let MsrFact::Fr(ct) = &cand {
                        if ct == term {
                            let mut next_linear = rem_linear.clone();
                            if let Some(c) = next_linear.get_mut(&cand) {
                                *c -= 1;
                                if *c == 0 {
                                    next_linear.remove(&cand);
                                }
                            }
                            let mut next_consumed = consumed.clone();
                            next_consumed.push(cand.clone());
                            match_rule_premises_rec(
                                state,
                                rule_name,
                                fire_idx,
                                premises,
                                idx + 1,
                                subst.clone(),
                                next_linear,
                                next_consumed,
                                top_pool,
                                nested_pool,
                                limit,
                                truncated,
                                synth_truncated,
                                out,
                            );
                            if *truncated {
                                return;
                            }
                        }
                    }
                }
            }
        }
        MsrFact::In(ref pat) | MsrFact::K(ref pat) => {
            let synth_limit = limit.saturating_sub(out.len()).saturating_add(1);
            let synth_substs = synthesize_pattern(
                pat,
                &state.knowledge,
                top_pool,
                nested_pool,
                synth_limit,
                synth_truncated,
            );
            let synth_hit_cap = synth_substs.len() >= synth_limit;
            for u in synth_substs {
                let next_subst = compose_subst(&subst, &u);
                match_rule_premises_rec(
                    state,
                    rule_name,
                    fire_idx,
                    premises,
                    idx + 1,
                    next_subst,
                    rem_linear.clone(),
                    consumed.clone(),
                    top_pool,
                    nested_pool,
                    limit,
                    truncated,
                    synth_truncated,
                    out,
                );
                if *truncated {
                    return;
                }
            }
            if synth_hit_cap {
                *truncated = true;
            }
        }
        MsrFact::Out(_) | MsrFact::Action(_, _) => {
            match_rule_premises_rec(
                state,
                rule_name,
                fire_idx,
                premises,
                idx + 1,
                subst,
                rem_linear,
                consumed,
                top_pool,
                nested_pool,
                limit,
                truncated,
                synth_truncated,
                out,
            );
        }
    }
}

/// Pattern-guided Dolev–Yao active intruder message synthesis:
/// returns all substitutions `σ` such that `apply_subst(pat, σ)` is derivable from `K`.
fn synthesize_pattern(
    pat: &Term,
    knowledge: &BTreeSet<Term>,
    top_pool: &[Term],
    nested_pool: &[Term],
    limit: usize,
    truncated: &mut bool,
) -> Vec<Subst> {
    let mut results = Vec::new();
    let mut seen = BTreeSet::new();
    let norm = pat.normalize();
    let pool = if matches!(norm, Term::Var(_)) {
        top_pool
    } else {
        nested_pool
    };
    synthesize_rec(&norm, knowledge, pool, 6, limit, &mut seen, &mut results, truncated);
    results
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rec(
    pat: &Term,
    knowledge: &BTreeSet<Term>,
    synth_pool: &[Term],
    depth: usize,
    limit: usize,
    seen: &mut BTreeSet<Subst>,
    out: &mut Vec<Subst>,
    truncated: &mut bool,
) {
    if out.len() >= limit {
        return;
    }

    // Fast path: ground pattern — simply check derivability in Dolev–Yao algebra!
    if pat.is_ground() {
        if attacker_can_derive_tracked(knowledge, pat, truncated) {
            let empty = BTreeMap::new();
            if seen.insert(empty.clone()) {
                out.push(empty);
            }
        }
        return;
    }

    if depth == 0 {
        *truncated = true;
        return;
    }

    // 1. Direct unification against every known term in `K` (replay / forwarding / MITM relay)
    //    Skip for bare `Var(_)` — handled via the symmetry-reduced `synth_pool` below.
    if !matches!(pat, Term::Var(_)) {
        for k_term in knowledge {
            for u in unify_equational(pat, k_term) {
                if seen.insert(u.clone()) {
                    out.push(u);
                    if out.len() >= limit {
                        return;
                    }
                }
            }
        }
    }

    // 2. Structural Dolev–Yao synthesis
    match pat {
        Term::Var(v) => {
            for cand in synth_pool {
                let mut s = BTreeMap::new();
                s.insert(v.clone(), cand.clone());
                if seen.insert(s.clone()) {
                    out.push(s);
                    if out.len() >= limit {
                        return;
                    }
                }
            }
        }
        Term::Pair(a, b)
        | Term::AEnc(a, b)
        | Term::SEnc(a, b)
        | Term::Sign(a, b)
        | Term::DhExp(a, b)
        | Term::Xor(a, b) => {
            // Synthesize the more constrained / ground subterm first (e.g. encryption key!)
            let (first, second) = if b.is_ground() && !a.is_ground() {
                (b.as_ref(), a.as_ref())
            } else {
                (a.as_ref(), b.as_ref())
            };
            let mut s1_list = Vec::new();
            let mut s1_seen = BTreeSet::new();
            synthesize_rec(
                first,
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                &mut s1_seen,
                &mut s1_list,
                truncated,
            );
            for s1 in s1_list {
                let next_second = apply_subst(second, &s1);
                let mut s2_list = Vec::new();
                let mut s2_seen = BTreeSet::new();
                synthesize_rec(
                    &next_second,
                    knowledge,
                    synth_pool,
                    depth - 1,
                    limit,
                    &mut s2_seen,
                    &mut s2_list,
                    truncated,
                );
                for s2 in s2_list {
                    let combined = compose_subst(&s1, &s2);
                    if seen.insert(combined.clone()) {
                        out.push(combined);
                        if out.len() >= limit {
                            return;
                        }
                    }
                }
            }
        }
        Term::Hash(a) => {
            synthesize_rec(a, knowledge, synth_pool, depth - 1, limit, seen, out, truncated);
        }
        Term::Kdf(args) => {
            synthesize_list(
                args,
                0,
                BTreeMap::new(),
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                seen,
                out,
                truncated,
            );
        }
        Term::App(name, args)
            if matches!(name.as_str(), "pk" | "pair_e" | "dec" | "inc" | "tag" | "mac") =>
        {
            synthesize_list(
                args,
                0,
                BTreeMap::new(),
                knowledge,
                synth_pool,
                depth - 1,
                limit,
                seen,
                out,
                truncated,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_list(
    pats: &[Term],
    idx: usize,
    cur: Subst,
    knowledge: &BTreeSet<Term>,
    synth_pool: &[Term],
    depth: usize,
    limit: usize,
    seen: &mut BTreeSet<Subst>,
    out: &mut Vec<Subst>,
    truncated: &mut bool,
) {
    if out.len() >= limit {
        return;
    }
    if idx == pats.len() {
        if seen.insert(cur.clone()) {
            out.push(cur);
        }
        return;
    }
    let next_pat = apply_subst(&pats[idx], &cur);
    let mut sub_list = Vec::new();
    let mut sub_seen = BTreeSet::new();
    synthesize_rec(
        &next_pat,
        knowledge,
        synth_pool,
        depth,
        limit,
        &mut sub_seen,
        &mut sub_list,
        truncated,
    );
    for s in sub_list {
        let combined = compose_subst(&cur, &s);
        synthesize_list(
            pats,
            idx + 1,
            combined,
            knowledge,
            synth_pool,
            depth,
            limit,
            seen,
            out,
            truncated,
        );
        if out.len() >= limit {
            return;
        }
    }
}

/// Evaluate all trace properties on a reachable MSR state.
/// Returns `Some((property_label, optional_leaked_term))` on the first violation.
fn check_properties(
    state: &MsrState,
    properties: &[TraceProperty],
    deriv_truncated: &mut Option<String>,
) -> Option<(String, Option<Term>)> {
    for prop in properties {
        match prop {
            TraceProperty::Secrecy {
                label,
                allow_compromise_before_heal,
            } => {
                let mut compromised = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == "Compromise" {
                            compromised = true;
                        } else if name == "Heal" {
                            compromised = false;
                        } else if name == label {
                            if *allow_compromise_before_heal && compromised {
                                continue;
                            }
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::InjectiveAgreement {
                commit_event,
                running_event,
            } => {
                // Track available (unmatched) running events before each commit event.
                let mut available_running: Vec<Vec<Term>> = Vec::new();
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == running_event {
                            available_running.push(args.clone());
                        } else if name == commit_event {
                            let matched_pos = available_running
                                .iter()
                                .position(|r_args| agreement_args_match(args, r_args));
                            if let Some(pos) = matched_pos {
                                available_running.remove(pos);
                            } else {
                                return Some((
                                    prop.label(),
                                    args.last().cloned(),
                                ));
                            }
                        }
                    }
                }
            }
            TraceProperty::ForwardSecrecy {
                secret_event,
                compromise_event,
            } => {
                let mut compromised_yet = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == compromise_event {
                            compromised_yet = true;
                        } else if name == secret_event && !compromised_yet {
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::PostCompromiseSecurity {
                secret_event,
                compromise_event,
                heal_event,
            } => {
                let mut saw_compromise = false;
                let mut healed_after_compromise = false;
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == compromise_event {
                            saw_compromise = true;
                            healed_after_compromise = false;
                        } else if name == heal_event && saw_compromise {
                            healed_after_compromise = true;
                        } else if name == secret_event && healed_after_compromise {
                            if let Some(secret) = args.first() {
                                let mut dt = false;
                                if attacker_can_derive_tracked(&state.knowledge, secret, &mut dt) {
                                    return Some((prop.label(), Some(secret.clone())));
                                }
                                if dt {
                                    deriv_truncated.get_or_insert_with(|| {
                                        format!(
                                            "attacker derivation fuel cap (12) reached while checking {} on {}",
                                            prop.label(),
                                            secret
                                        )
                                    });
                                }
                            }
                        }
                    }
                }
            }
            TraceProperty::RevocationEnforced {
                revoke_event,
                decrypt_event,
            } => {
                let mut revoked: BTreeSet<Term> = BTreeSet::new();
                for act in &state.actions {
                    if let MsrFact::Action(name, args) = act {
                        if name == revoke_event {
                            if let Some(party) = args.first() {
                                revoked.insert(party.clone());
                            }
                        } else if name == decrypt_event {
                            if let Some(party) = args.first() {
                                if revoked.contains(party) {
                                    return Some((
                                        prop.label(),
                                        args.get(1).cloned().or_else(|| Some(party.clone())),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// Match `Commit(a, b, rest...)` against `Running(b, a, rest...)` (standard Lowe/Tamarin
/// swapped-partner convention); for arity < 2, exact match.
fn agreement_args_match(commit_args: &[Term], running_args: &[Term]) -> bool {
    if commit_args.len() != running_args.len() {
        return false;
    }
    if commit_args.len() < 2 {
        return commit_args == running_args;
    }
    commit_args[0] == running_args[1]
        && commit_args[1] == running_args[0]
        && commit_args[2..] == running_args[2..]
}

// ============================================================================
// 4. Automatic `.oven` `TypedIr` → MSR Lowering & Symbolic Analysis
// ============================================================================

/// Lowered symbolic MSR + Horn model extracted automatically from a `.oven` `protocol`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoweredProtocolModel {
    pub protocol_name: String,
    pub parties: Vec<String>,
    pub threat_model: Option<String>,
    pub has_on_heal: bool,
    pub has_verify: bool,
    pub initial_state: MsrInitialState,
    pub rules: Vec<MsrRule>,
    pub properties: Vec<TraceProperty>,
    pub horn_clauses: Vec<HornClause>,
    #[serde(default)]
    pub lowering_incomplete: bool,
    #[serde(default)]
    pub lowering_incomplete_reasons: Vec<String>,
}

fn default_msr_engine_id() -> String {
    "native-symbolic-msr".to_string()
}

fn default_msr_trust_level() -> String {
    "EXPERIMENTAL".to_string()
}

/// Symbolic verification report for a single `.oven` protocol declaration.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolicProtocolReport {
    pub protocol_name: String,
    pub rule_count: usize,
    pub property_results: Vec<(String, MsrVerdict)>,
    pub overall_verdict: MsrVerdict,
    #[serde(default = "default_msr_engine_id")]
    pub engine_id: String,
    #[serde(default = "default_msr_trust_level")]
    pub trust_level: String,
}

fn collect_scheme_kinds(ir: &TypedIr) -> BTreeMap<String, SchemeKind> {
    let mut name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for s in &ir.schemes {
        *name_counts.entry(s.name.as_str()).or_insert(0) += 1;
    }
    let mut out = BTreeMap::new();
    for s in &ir.schemes {
        if let Some(kind) = s.effective_kind {
            out.insert(s.qualified_name.clone(), kind);
            if name_counts.get(s.name.as_str()).copied() == Some(1) {
                out.insert(s.name.clone(), kind);
            }
        }
    }
    out
}

/// Lower every `protocol` declaration in a `TypedIr` into an executable MSR + Horn model.
pub fn lower_ir_to_msr_models(ir: &TypedIr) -> Vec<LoweredProtocolModel> {
    let proto_irs: BTreeMap<String, proofoven_ir::ProtocolIr> = ir
        .protocols()
        .into_iter()
        .map(|p| (p.name.clone(), p))
        .collect();
    let schemes = collect_scheme_kinds(ir);

    let mut decls = Vec::new();
    collect_protocol_decls(&ir.ast.items, &mut decls);

    let mut models = Vec::new();
    for decl in decls {
        if let TopDecl::Protocol {
            name,
            threat,
            body,
            ..
        } = &decl.node
        {
            let pir = proto_irs.get(name);
            models.push(lower_single_protocol(
                name,
                threat.as_deref(),
                body,
                pir,
                &schemes,
            ));
        }
    }
    models
}

/// Automatically lower and symbolically verify every `protocol` in a `TypedIr`.
pub fn analyze_ir_symbolic(ir: &TypedIr, budget: &MsrBudget) -> Vec<SymbolicProtocolReport> {
    let models = lower_ir_to_msr_models(ir);
    models
        .into_iter()
        .map(|model| {
            if model.lowering_incomplete {
                let reason = if model.lowering_incomplete_reasons.is_empty() {
                    "symbolic MSR lowering was incomplete".to_string()
                } else {
                    format!(
                        "lowering incomplete: {}",
                        model.lowering_incomplete_reasons.join("; ")
                    )
                };
                let verdict = MsrVerdict::BudgetExhausted {
                    states_explored: 0,
                    reason,
                };
                let property_results = if model.properties.is_empty() {
                    vec![("ModelCompleteness".to_string(), verdict.clone())]
                } else {
                    model
                        .properties
                        .iter()
                        .map(|p| (p.label(), verdict.clone()))
                        .collect()
                };
                return SymbolicProtocolReport {
                    protocol_name: model.protocol_name,
                    rule_count: model.rules.len(),
                    property_results,
                    overall_verdict: verdict,
                    engine_id: default_msr_engine_id(),
                    trust_level: default_msr_trust_level(),
                };
            }

            // Single-pass combined verification over all properties at once:
            // if Verified, every property holds simultaneously in a single state-space traversal!
            let combined = verify_msr_protocol(
                &model.initial_state,
                &model.rules,
                &model.properties,
                budget,
            );
            let property_results = match &combined {
                MsrVerdict::Verified { .. } => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
                _ if model.properties.len() <= 1 => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
                MsrVerdict::AttackFound {
                    property_violated, ..
                } => model
                    .properties
                    .iter()
                    .map(|p| {
                        let lbl = p.label();
                        if &lbl == property_violated {
                            (lbl, combined.clone())
                        } else {
                            let v = verify_msr_protocol(
                                &model.initial_state,
                                &model.rules,
                                std::slice::from_ref(p),
                                budget,
                            );
                            (lbl, v)
                        }
                    })
                    .collect(),
                MsrVerdict::BudgetExhausted { .. } => model
                    .properties
                    .iter()
                    .map(|p| (p.label(), combined.clone()))
                    .collect(),
            };

            SymbolicProtocolReport {
                protocol_name: model.protocol_name,
                rule_count: model.rules.len(),
                property_results,
                overall_verdict: combined,
                engine_id: default_msr_engine_id(),
                trust_level: default_msr_trust_level(),
            }
        })
        .collect()
}

fn collect_protocol_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => out.push(item),
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_protocol_decls(body, out),
            _ => {}
        }
    }
}

#[derive(Debug, Default)]
struct StructuralSecretInfo {
    explicit_secret_vars: BTreeSet<String>,
    key_slot_vars: BTreeSet<String>,
    nonce_slot_vars: BTreeSet<String>,
    leaked_vars: BTreeSet<String>,
    declassified_vars: BTreeSet<String>,
    pke_parties: BTreeSet<String>,
    schemes: BTreeMap<String, SchemeKind>,
    lowering_errors: Vec<String>,
}

#[derive(Debug, Clone)]
struct PendingMsg {
    from: String,
    field_names: Vec<String>,
    field_is_group: Vec<bool>,
    pke_plaintext: Option<Term>,
    pke_elem_origins: Vec<Option<(String, String)>>,
    expected_shape: Term,
}

#[derive(Debug, Default)]
struct LowerProtoState {
    parties: BTreeSet<String>,
    party_list: Vec<String>,
    party_env: BTreeMap<String, BTreeMap<String, Term>>,
    party_group_vars: BTreeMap<String, BTreeSet<String>>,
    party_step: BTreeMap<String, usize>,
    party_state_vars: BTreeMap<String, Vec<String>>,
    party_peer_vars: BTreeMap<String, BTreeMap<String, (String, String)>>,
    party_var_origin: BTreeMap<String, BTreeMap<String, (String, String)>>,
    /// Maps recipient -> pending incoming messages.
    pending_in: BTreeMap<String, Vec<PendingMsg>>,
    secret_info: StructuralSecretInfo,
    schemes: BTreeMap<String, SchemeKind>,
    rules: Vec<MsrRule>,
    horn_clauses: Vec<HornClause>,
    secrets_emitted: Vec<Term>,
    has_verify: bool,
    has_on_heal: bool,
    on_heal_refreshes: bool,
    on_heal_args: Vec<String>,
    threat_is_malicious: bool,
    uses_party_pke: bool,
    uses_claim_secret: bool,
    lowering_incomplete: bool,
    lowering_incomplete_reasons: Vec<String>,
    rule_seq: usize,
}

const DISHONEST_PEER_ID: &str = "DishonestI";

fn record_lowering_incomplete(st: &mut LowerProtoState, reason: impl Into<String>) {
    let msg = reason.into();
    st.lowering_incomplete = true;
    if !st.lowering_incomplete_reasons.contains(&msg) {
        st.lowering_incomplete_reasons.push(msg);
    }
}

fn match_key_owner(ident: &str, prefix: &str, parties: &[String]) -> Option<String> {
    let suffix = ident.strip_prefix(prefix)?;
    if suffix.is_empty() {
        return None;
    }
    for p in parties {
        if p == suffix {
            return Some(p.clone());
        }
    }
    let ci_matches: Vec<&String> = parties
        .iter()
        .filter(|p| p.eq_ignore_ascii_case(suffix))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    if ci_matches.len() > 1 {
        return None;
    }
    if suffix.len() == 1 && suffix.as_bytes()[0].is_ascii_alphabetic() {
        let suf_lower = suffix.to_ascii_lowercase();
        let matches: Vec<&String> = parties
            .iter()
            .filter(|p| p.to_ascii_lowercase().starts_with(&suf_lower))
            .collect();
        if matches.len() == 1 {
            return Some(matches[0].clone());
        }
    }
    None
}

fn lower_single_protocol(
    name: &str,
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    pir: Option<&proofoven_ir::ProtocolIr>,
    schemes: &BTreeMap<String, SchemeKind>,
) -> LoweredProtocolModel {
    let mut st = LowerProtoState::default();
    st.schemes = schemes.clone();
    st.secret_info.schemes = schemes.clone();
    if let Some(p) = pir {
        for party in &p.parties {
            st.parties.insert(party.clone());
        }
    }

    // First pass: gather all party names and structural secret/key/declassification info
    gather_parties(body, &mut st.parties);
    if st.parties.is_empty() {
        st.parties.insert("Alice".to_string());
        st.parties.insert("Bob".to_string());
    }
    st.party_list = st.parties.iter().cloned().collect();
    collect_structural_secret_info_proto(body, &st.party_list, &mut st.secret_info);
    let lowering_errs = std::mem::take(&mut st.secret_info.lowering_errors);
    for err in lowering_errs {
        record_lowering_incomplete(&mut st, err);
    }

    st.threat_is_malicious = pir
        .and_then(|p| p.corruption_mode.as_ref())
        .is_some_and(|m| {
            matches!(
                m,
                CorruptionMode::Malicious | CorruptionMode::Mobile { .. } | CorruptionMode::Adaptive
            )
        })
        || threat.is_some_and(|t| {
            let tl = t.to_lowercase();
            tl.contains("malicious")
                || tl.contains("active")
                || tl.contains("dolev")
                || tl.contains("byzantine")
                || tl.contains("mobile")
                || tl.contains("adaptive")
        });
    st.uses_party_pke = !st.secret_info.pke_parties.is_empty();

    let mut initial = MsrInitialState::default();
    for p in &st.parties {
        initial.initial_knowledge.push(Term::pub_const(p));
        initial.linear_facts.push(MsrFact::linear(
            format!("Step_{p}"),
            vec![Term::pub_const("0")],
        ));
        st.party_step.insert(p.clone(), 0);
        st.party_env.insert(p.clone(), BTreeMap::new());
        st.party_group_vars.insert(p.clone(), BTreeSet::new());
        st.party_var_origin.insert(p.clone(), BTreeMap::new());
    }

    // Second pass: lower rounds, party blocks, send arrows, and on_heal handlers
    lower_proto_stmts(body, &mut st, 0);

    // Populate Ltk/Pk facts if any lowered rule references long-term keys or party PKE keys.
    let uses_ltk = st.uses_party_pke
        || st.rules.iter().any(|r| {
            r.premises
                .iter()
                .any(|p| matches!(p, MsrFact::Persist(n, _) if n == "Ltk" || n == "Pk"))
        });
    if uses_ltk {
        for p in &st.parties {
            let sk = Term::fresh(format!("ltk_{p}"), 0);
            initial
                .persist_facts
                .push(MsrFact::persist("Ltk", vec![Term::pub_const(p), sk.clone()]));
            initial
                .persist_facts
                .push(MsrFact::persist("Pk", vec![Term::pub_const(p), Term::pk(sk.clone())]));
            initial.initial_knowledge.push(Term::pk(sk));
            if st.threat_is_malicious && st.uses_party_pke {
                initial
                    .persist_facts
                    .push(MsrFact::persist("Honest", vec![Term::pub_const(p)]));
            }
        }
        // Under malicious threat models with party-owned PKE keys, model a legitimate
        // dishonest insider whose secret key is known to the adversary (Lowe's MitM).
        if st.threat_is_malicious && st.uses_party_pke {
            let dish_id = Term::pub_const(DISHONEST_PEER_ID);
            let dish_sk = Term::fresh(format!("ltk_{DISHONEST_PEER_ID}"), 0);
            let dish_pk = Term::pk(dish_sk.clone());
            initial
                .persist_facts
                .push(MsrFact::persist("Ltk", vec![dish_id.clone(), dish_sk.clone()]));
            initial
                .persist_facts
                .push(MsrFact::persist("Pk", vec![dish_id.clone(), dish_pk.clone()]));
            initial.initial_knowledge.push(dish_id);
            initial.initial_knowledge.push(dish_pk);
            initial.initial_knowledge.push(dish_sk);
        }
    }

    if st.uses_claim_secret {
        st.rules.push(MsrRule::new(
            format!("{name}_CheckHonestSecret"),
            vec![
                MsrFact::linear(
                    "ClaimSecret",
                    vec![Term::var("claim_peer"), Term::var("claim_val")],
                ),
                MsrFact::persist("Honest", vec![Term::var("claim_peer")]),
            ],
            vec![MsrFact::action("Secret", vec![Term::var("claim_val")])],
            vec![],
        ));
    }

    // If protocol has a Mobile/Adaptive threat or `on_heal` hook, emit Compromise + Heal rules
    let is_mobile_or_adaptive = pir
        .and_then(|p| p.corruption_mode.as_ref())
        .is_some_and(|m| matches!(m, CorruptionMode::Mobile { .. } | CorruptionMode::Adaptive))
        || threat.is_some_and(|t| {
            let tl = t.to_lowercase();
            tl.contains("mobile") || tl.contains("adaptive")
        });

    let mut properties = Vec::new();
    let has_secrets = !st.secrets_emitted.is_empty();

    if st.has_on_heal {
        let member = st
            .on_heal_args
            .first()
            .cloned()
            .or_else(|| st.parties.iter().next().cloned())
            .unwrap_or_else(|| "Member".to_string());
        let epoch0_key = Term::fresh("epoch0_key", 0);
        initial.linear_facts.push(MsrFact::linear(
            "EpochState",
            vec![Term::pub_const(&member), epoch0_key.clone()],
        ));

        // Compromise rule: leaks epoch0_key and marks state compromised
        st.rules.push(MsrRule::new(
            format!("{name}_Compromise"),
            vec![MsrFact::linear(
                "EpochState",
                vec![Term::var("m"), Term::var("ek0")],
            )],
            vec![MsrFact::action("Compromise", vec![Term::var("m")])],
            vec![
                MsrFact::linear("CompromisedState", vec![Term::var("m"), Term::var("ek0")]),
                MsrFact::out(Term::var("ek0")),
            ],
        ));

        // OnHeal rule: refreshes with fresh entropy iff `on_heal` body samples randomness
        if st.on_heal_refreshes {
            let healed_key = Term::kdf(vec![Term::var("delta_share"), Term::var("m")]);
            st.rules.push(MsrRule::new(
                format!("{name}_OnHeal"),
                vec![
                    MsrFact::linear("CompromisedState", vec![Term::var("m"), Term::var("ek0")]),
                    MsrFact::fr(Term::var("delta_share")),
                ],
                vec![
                    MsrFact::action("Heal", vec![Term::var("m")]),
                    MsrFact::action("Secret", vec![healed_key.clone()]),
                ],
                vec![MsrFact::linear(
                    "HealedState",
                    vec![Term::var("m"), healed_key],
                )],
            ));
        } else {
            let unhealed_key = Term::kdf(vec![Term::var("ek0"), Term::var("m")]);
            st.rules.push(MsrRule::new(
                format!("{name}_OnHeal_NoRefresh"),
                vec![MsrFact::linear(
                    "CompromisedState",
                    vec![Term::var("m"), Term::var("ek0")],
                )],
                vec![
                    MsrFact::action("Heal", vec![Term::var("m")]),
                    MsrFact::action("Secret", vec![unhealed_key.clone()]),
                ],
                vec![MsrFact::linear(
                    "HealedState",
                    vec![Term::var("m"), unhealed_key],
                )],
            ));
        }

        properties.push(TraceProperty::PostCompromiseSecurity {
            secret_event: "Secret".to_string(),
            compromise_event: "Compromise".to_string(),
            heal_event: "Heal".to_string(),
        });
    } else if is_mobile_or_adaptive && has_secrets {
        // Mobile/adaptive threat without an `on_heal` handler: model compromise
        properties.push(TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        });
    }

    if has_secrets {
        let already_has_secrecy = properties
            .iter()
            .any(|p| matches!(p, TraceProperty::Secrecy { label, .. } if label == "Secret"));
        if !already_has_secrecy {
            properties.push(TraceProperty::Secrecy {
                label: "Secret".to_string(),
                allow_compromise_before_heal: st.has_on_heal,
            });
        }
    }

    if properties.is_empty() {
        record_lowering_incomplete(
            &mut st,
            "vacuous protocol model: no security obligation (e.g. Secret action) was emitted",
        );
    }

    LoweredProtocolModel {
        protocol_name: name.to_string(),
        parties: st.parties.into_iter().collect(),
        threat_model: threat.map(ToString::to_string),
        has_on_heal: st.has_on_heal,
        has_verify: st.has_verify,
        initial_state: initial,
        rules: st.rules,
        properties,
        horn_clauses: st.horn_clauses,
        lowering_incomplete: st.lowering_incomplete,
        lowering_incomplete_reasons: st.lowering_incomplete_reasons,
    }
}

fn gather_parties(stmts: &[Spanned<ProtoStmt>], parties: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::PartyBlock { party, .. } => {
                parties.insert(party.clone());
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                parties.insert(from.clone());
                parties.insert(to.clone());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => gather_parties(body, parties),
            ProtoStmt::State(_) | ProtoStmt::OnHandler { .. } | ProtoStmt::Stmt(_) => {}
        }
    }
}

fn lower_proto_stmts(stmts: &[Spanned<ProtoStmt>], st: &mut LowerProtoState, round_hint: u64) {
    let mut i = 0;
    while i < stmts.len() {
        match &stmts[i].node {
            ProtoStmt::ManualRound { round_num, body } => {
                lower_proto_stmts(body, st, *round_num);
            }
            ProtoStmt::LoopRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                lower_proto_stmts(body, st, round_hint + 1);
            }
            ProtoStmt::PartyBlock { party, body } => {
                // Look ahead for immediately following SendArrow(s) originating from `party`
                let mut outgoing_arrows = Vec::new();
                while i + 1 < stmts.len() {
                    if let ProtoStmt::SendArrow { from, to, msg } = &stmts[i + 1].node {
                        if from == party {
                            outgoing_arrows.push((to.clone(), msg.clone()));
                            i += 1;
                            continue;
                        }
                    }
                    break;
                }
                lower_party_block(party, body, &outgoing_arrows, round_hint, st);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                lower_party_block(from, &[], &[(to.clone(), msg.clone())], round_hint, st);
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                body,
                ..
            } => {
                if trigger == "on_heal" || trigger == "heal" {
                    st.has_on_heal = true;
                    for a in args {
                        if let Expr::Ident(id) = &a.node {
                            st.on_heal_args.push(id.clone());
                        }
                    }
                    if stmts_sample_fresh(body) {
                        st.on_heal_refreshes = true;
                    }
                }
            }
            ProtoStmt::State(_) | ProtoStmt::Stmt(_) => {}
        }
        i += 1;
    }
}

fn stmts_sample_fresh(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Sample { .. } => return true,
            Stmt::Assign { value, .. } => {
                if expr_has_inline_sample(&value.node) {
                    return true;
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_sample_fresh(then_branch)
                    || else_branch.as_deref().is_some_and(stmts_sample_fresh)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_has_inline_sample(expr: &Expr) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node).to_lowercase();
            if name.contains("keygen") || name.contains("encaps") || name.contains("random") {
                return true;
            }
            args.iter().any(|a| expr_has_inline_sample(&a.value.node))
        }
        _ => false,
    }
}

#[derive(Debug, Clone)]
enum ConstVal {
    Bool(bool),
    Int(i128),
    Bytes(Vec<u8>),
    Str(String),
}

fn eval_const_val(expr: &Expr) -> Option<ConstVal> {
    match expr {
        Expr::Bool(b) => Some(ConstVal::Bool(*b)),
        Expr::Int(n) => Some(ConstVal::Int(*n)),
        Expr::BigInt(s) => s.replace('_', "").parse::<i128>().ok().map(ConstVal::Int),
        Expr::HexBytes(bs) => Some(ConstVal::Bytes(bs.clone())),
        Expr::Str(s) => Some(ConstVal::Str(s.clone())),
        Expr::Unary { op, expr } => match (op, eval_const_val(&expr.node)?) {
            (UnaryOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
            (UnaryOp::Neg, ConstVal::Int(n)) => n.checked_neg().map(ConstVal::Int),
            _ => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::And) {
                if let Some(false) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(false));
                }
            } else if matches!(op, BinOp::Or) {
                if let Some(true) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(true));
                }
            } else if matches!(op, BinOp::Implies) {
                if let Some(false) = eval_const_bool(&lhs.node) {
                    return Some(ConstVal::Bool(true));
                }
            }
            let l = eval_const_val(&lhs.node)?;
            let r = eval_const_val(&rhs.node)?;
            match (op, l, r) {
                (BinOp::Eq, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Bytes(a), ConstVal::Bytes(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Bytes(a), ConstVal::Bytes(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Eq, ConstVal::Str(a), ConstVal::Str(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Str(a), ConstVal::Str(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a < b)),
                (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a <= b)),
                (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a > b)),
                (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a >= b)),
                (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_add(b).map(ConstVal::Int),
                (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_sub(b).map(ConstVal::Int),
                (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_mul(b).map(ConstVal::Int),
                (BinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
                (BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
                (BinOp::Implies, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(!a || b)),
                (BinOp::Iff, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a == b)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_bool(expr: &Expr) -> Option<bool> {
    match eval_const_val(expr) {
        Some(ConstVal::Bool(b)) => Some(b),
        _ => None,
    }
}

fn flatten_pair_term(term: &Term, out: &mut Vec<Term>) {
    match term {
        Term::Pair(a, b) => {
            out.push((**a).clone());
            flatten_pair_term(b, out);
        }
        other => out.push(other.clone()),
    }
}

fn collect_pke_dec_targets(
    stmts: &[Spanned<Stmt>],
    party: &str,
    parties: &[String],
    out: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let idents = pattern_idents(pattern);
                if idents.len() == 1 {
                    if let Expr::Call { callee, args, .. } = &value.node {
                        let name = expr_callee_name(&callee.node);
                        let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
                        if tail_lc == "pke_dec" || tail_lc.contains("pke_dec") || tail_lc == "adec" {
                            if let Ok(resolved) = resolve_call_args_aead_flex(&name, args) {
                                if resolved.len() == 2 {
                                    let sk_ok = match resolved[0] {
                                        Expr::Ident(id) if id == "sk" => true,
                                        Expr::Ident(id) => {
                                            match_key_owner(id, "sk_", parties).as_deref()
                                                == Some(party)
                                        }
                                        _ => false,
                                    };
                                    if sk_ok {
                                        if let Expr::Ident(ct_var) = resolved[1] {
                                            out.entry(ct_var.clone())
                                                .or_insert_with(|| idents[0].clone());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool(&cond.node) {
                Some(true) => collect_pke_dec_targets(then_branch, party, parties, out),
                Some(false) => {
                    if let Some(eb) = else_branch {
                        collect_pke_dec_targets(eb, party, parties, out);
                    }
                }
                None => {}
            },
            _ => {}
        }
    }
}

fn collect_party_key_refs(
    stmts: &[Spanned<Stmt>],
    outgoing: &[(String, Spanned<Expr>)],
    parties: &[String],
    pk_refs: &mut BTreeMap<String, String>,
    sk_refs: &mut BTreeMap<String, String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_expr_key_refs(&value.node, parties, pk_refs, sk_refs),
            Stmt::Send { msg, .. } | Stmt::Output(msg) => {
                collect_expr_key_refs(&msg.node, parties, pk_refs, sk_refs)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs)
            }
            Stmt::Leak(args) => {
                for a in args {
                    collect_expr_key_refs(&a.value.node, parties, pk_refs, sk_refs);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs);
                collect_party_key_refs(then_branch, &[], parties, pk_refs, sk_refs);
                if let Some(eb) = else_branch {
                    collect_party_key_refs(eb, &[], parties, pk_refs, sk_refs);
                }
            }
            _ => {}
        }
    }
    for (_, msg) in outgoing {
        collect_expr_key_refs(&msg.node, parties, pk_refs, sk_refs);
    }
}

fn collect_expr_key_refs(
    expr: &Expr,
    parties: &[String],
    pk_refs: &mut BTreeMap<String, String>,
    sk_refs: &mut BTreeMap<String, String>,
) {
    match expr {
        Expr::Ident(id) => {
            if let Some(owner) = match_key_owner(id, "pk_", parties) {
                pk_refs.insert(id.clone(), owner);
            } else if let Some(owner) = match_key_owner(id, "sk_", parties) {
                sk_refs.insert(id.clone(), owner);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_key_refs(&x.node, parties, pk_refs, sk_refs);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_key_refs(&lhs.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&rhs.node, parties, pk_refs, sk_refs);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) => {
            collect_expr_key_refs(&expr.node, parties, pk_refs, sk_refs);
        }
        Expr::Call { callee, args, .. } => {
            collect_expr_key_refs(&callee.node, parties, pk_refs, sk_refs);
            for a in args {
                collect_expr_key_refs(&a.value.node, parties, pk_refs, sk_refs);
            }
        }
        Expr::Field { base, .. } => collect_expr_key_refs(&base.node, parties, pk_refs, sk_refs),
        Expr::Index { base, index } => {
            collect_expr_key_refs(&base.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&index.node, parties, pk_refs, sk_refs);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_key_refs(&cond.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&then_expr.node, parties, pk_refs, sk_refs);
            collect_expr_key_refs(&else_expr.node, parties, pk_refs, sk_refs);
        }
        _ => {}
    }
}

fn ensure_peer_binding(
    party: &str,
    nominal_peer: &str,
    peer_vars: &mut BTreeMap<String, (String, String)>,
    premises: &mut Vec<MsrFact>,
    new_state_vars: &mut Vec<String>,
) -> (String, String) {
    if let Some(existing) = peer_vars.get(nominal_peer) {
        return existing.clone();
    }
    let peer_var = format!("peer_{party}_{nominal_peer}");
    let pk_peer_var = format!("pk_peer_{party}_{nominal_peer}");
    premises.push(MsrFact::persist(
        "Pk",
        vec![Term::var(&peer_var), Term::var(&pk_peer_var)],
    ));
    if !new_state_vars.contains(&peer_var) {
        new_state_vars.push(peer_var.clone());
    }
    if !new_state_vars.contains(&pk_peer_var) {
        new_state_vars.push(pk_peer_var.clone());
    }
    let entry = (peer_var, pk_peer_var);
    peer_vars.insert(nominal_peer.to_string(), entry.clone());
    entry
}

fn emit_secret_action(
    t: Term,
    party_peer_vars: &BTreeMap<String, (String, String)>,
    threat_is_malicious: bool,
    uses_party_pke: bool,
    st: &mut LowerProtoState,
    actions: &mut Vec<MsrFact>,
    conclusions: &mut Vec<MsrFact>,
) {
    st.secrets_emitted.push(t.clone());
    if threat_is_malicious && uses_party_pke && party_peer_vars.len() == 1 {
        let (peer_var, _) = party_peer_vars.values().next().unwrap();
        conclusions.push(MsrFact::linear(
            "ClaimSecret",
            vec![Term::var(peer_var), t],
        ));
        st.uses_claim_secret = true;
    } else {
        actions.push(MsrFact::action("Secret", vec![t]));
    }
}

fn extract_pke_pt_origins(
    expr: &Expr,
    local_origin: &BTreeMap<String, (String, String)>,
) -> Vec<Option<(String, String)>> {
    match expr {
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| match &e.node {
                Expr::Ident(id) => local_origin.get(id).cloned(),
                _ => None,
            })
            .collect(),
        Expr::Ident(id) => vec![local_origin.get(id).cloned()],
        _ => vec![None],
    }
}

fn lower_party_block(
    party: &str,
    stmts: &[Spanned<Stmt>],
    outgoing: &[(String, Spanned<Expr>)],
    round_hint: u64,
    st: &mut LowerProtoState,
) {
    let cur_step = *st.party_step.get(party).unwrap_or(&0);
    let next_step = cur_step + 1;
    st.rule_seq += 1;
    let rule_name = format!("{party}_r{round_hint}_s{}", st.rule_seq);

    let prev_vars = st
        .party_state_vars
        .get(party)
        .cloned()
        .unwrap_or_default();

    let mut premises = Vec::new();
    let mut actions = Vec::new();
    let mut conclusions = Vec::new();

    // Linear state premise carrying previously established local variables
    let mut state_in_args = vec![Term::pub_const(cur_step.to_string())];
    for v in &prev_vars {
        state_in_args.push(Term::var(v));
    }
    premises.push(MsrFact::linear(format!("Step_{party}"), state_in_args));

    let ltk_var = format!("ltk_{party}");

    let mut local_env: BTreeMap<String, Term> = st
        .party_env
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut group_vars: BTreeSet<String> = st
        .party_group_vars
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut local_origin: BTreeMap<String, (String, String)> = st
        .party_var_origin
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut peer_vars: BTreeMap<String, (String, String)> = st
        .party_peer_vars
        .get(party)
        .cloned()
        .unwrap_or_default();
    let mut local_pke_pt: BTreeMap<String, (Term, Vec<Option<(String, String)>>)> =
        BTreeMap::new();
    for v in &prev_vars {
        local_env.insert(v.clone(), Term::var(v));
    }
    local_env.insert("sk".to_string(), Term::var(&ltk_var));

    let mut new_state_vars = prev_vars.clone();

    // Pre-scan key references in this party block to bind `pk_*` / `sk_*` cleanly.
    let mut pk_refs = BTreeMap::new();
    let mut sk_refs = BTreeMap::new();
    collect_party_key_refs(stmts, outgoing, &st.party_list, &mut pk_refs, &mut sk_refs);
    for (ident, owner) in sk_refs {
        if owner == party {
            local_env.insert(ident, Term::var(&ltk_var));
        } else {
            let other_ltk = format!("ltk_{owner}");
            premises.push(MsrFact::persist(
                "Ltk",
                vec![Term::pub_const(&owner), Term::var(&other_ltk)],
            ));
            local_env.insert(ident, Term::var(other_ltk));
        }
    }
    for (ident, owner) in pk_refs {
        if owner == party {
            let self_pk_var = format!("pk_self_{party}");
            if !local_env.contains_key(&ident) {
                premises.push(MsrFact::persist(
                    "Pk",
                    vec![Term::pub_const(party), Term::var(&self_pk_var)],
                ));
            }
            local_env.insert(ident, Term::var(self_pk_var));
        } else if st.threat_is_malicious && st.uses_party_pke {
            let (_, pk_peer_var) = ensure_peer_binding(
                party,
                &owner,
                &mut peer_vars,
                &mut premises,
                &mut new_state_vars,
            );
            local_env.insert(ident, Term::var(pk_peer_var));
        } else {
            let pk_var = format!("pk_party_{owner}");
            premises.push(MsrFact::persist(
                "Pk",
                vec![Term::pub_const(&owner), Term::var(&pk_var)],
            ));
            local_env.insert(ident, Term::var(pk_var));
        }
    }

    // Consume any pending incoming network messages addressed to `party`
    let mut pke_dec_targets = BTreeMap::new();
    collect_pke_dec_targets(stmts, party, &st.party_list, &mut pke_dec_targets);
    let mut unpacked_pke_targets = BTreeSet::new();

    if let Some(incoming) = st.pending_in.remove(party) {
        for pending in incoming {
            if pending.field_names.is_empty() {
                premises.push(MsrFact::inp(pending.expected_shape));
            } else if pending.field_names.len() == 1
                && pending.pke_plaintext.is_some()
                && pke_dec_targets.contains_key(&pending.field_names[0])
            {
                let msg_name = &pending.field_names[0];
                let assigned_var = pke_dec_targets.get(msg_name).unwrap().clone();
                let pt_template = pending.pke_plaintext.as_ref().unwrap();
                let mut elems = Vec::new();
                flatten_pair_term(pt_template, &mut elems);

                let mut pat_elems = Vec::with_capacity(elems.len());
                let mut bound_assigned = false;
                for (idx, elem) in elems.into_iter().enumerate() {
                    let orig = pending
                        .pke_elem_origins
                        .get(idx)
                        .and_then(|o| o.as_ref());
                    if matches!(&elem, Term::Pub(p) if p == &pending.from)
                        && st.threat_is_malicious
                        && st.uses_party_pke
                    {
                        let (peer_var, _) = ensure_peer_binding(
                            party,
                            &pending.from,
                            &mut peer_vars,
                            &mut premises,
                            &mut new_state_vars,
                        );
                        pat_elems.push(Term::var(peer_var));
                    } else if let Some((orig_party, orig_var)) = orig {
                        if orig_party == party {
                            pat_elems.push(Term::var(orig_var));
                            if !bound_assigned {
                                local_env.insert(assigned_var.clone(), Term::var(orig_var));
                            }
                        } else if !bound_assigned {
                            pat_elems.push(Term::var(&assigned_var));
                            local_env.insert(assigned_var.clone(), Term::var(&assigned_var));
                            local_origin.insert(
                                assigned_var.clone(),
                                (orig_party.clone(), orig_var.clone()),
                            );
                            if !new_state_vars.contains(&assigned_var) {
                                new_state_vars.push(assigned_var.clone());
                            }
                            bound_assigned = true;
                        } else {
                            let fv = format!("in_{msg_name}_{idx}");
                            pat_elems.push(Term::var(fv));
                        }
                    } else if !bound_assigned && !matches!(&elem, Term::Pub(_)) {
                        pat_elems.push(Term::var(&assigned_var));
                        local_env.insert(assigned_var.clone(), Term::var(&assigned_var));
                        if !new_state_vars.contains(&assigned_var) {
                            new_state_vars.push(assigned_var.clone());
                        }
                        bound_assigned = true;
                    } else if matches!(&elem, Term::Pub(_)) {
                        pat_elems.push(elem);
                    } else {
                        let fv = format!("in_{msg_name}_{idx}");
                        pat_elems.push(Term::var(fv));
                    }
                }
                let pat_pt = Term::tuple(pat_elems);
                premises.push(MsrFact::inp(Term::aenc(
                    pat_pt,
                    Term::pk(Term::var(&ltk_var)),
                )));
                unpacked_pke_targets.insert(assigned_var);
            } else {
                // Build a pattern with fresh pattern variables for each received field
                let pat_vars: Vec<Term> = pending
                    .field_names
                    .iter()
                    .enumerate()
                    .map(|(idx, fname)| {
                        let vname = format!("in_{fname}");
                        local_env.insert(fname.clone(), Term::var(&vname));
                        if pending.field_is_group.get(idx).copied().unwrap_or(false) {
                            group_vars.insert(fname.clone());
                            group_vars.insert(vname.clone());
                        }
                        if !new_state_vars.contains(&vname) {
                            new_state_vars.push(vname.clone());
                        }
                        Term::var(vname)
                    })
                    .collect();
                let in_pat = if pat_vars.len() == 1 {
                    pat_vars[0].clone()
                } else {
                    Term::tuple(pat_vars)
                };
                premises.push(MsrFact::inp(in_pat));
            }
        }
    }

    // Lower statements recursively (handling constant control flow and failing closed on runtime guards).
    let mut ctx = PartyLowerCtx {
        party,
        ltk_var: &ltk_var,
        local_env: &mut local_env,
        group_vars: &mut group_vars,
        local_origin: &mut local_origin,
        peer_vars: &mut peer_vars,
        local_pke_pt: &mut local_pke_pt,
        new_state_vars: &mut new_state_vars,
        unpacked_pke_targets: &unpacked_pke_targets,
        premises: &mut premises,
        actions: &mut actions,
        conclusions: &mut conclusions,
        st,
    };
    let aborted = lower_party_stmts(stmts, &mut ctx);

    // Lower outgoing `party -> recipient: msg` arrows only if control flow did not abort.
    if !aborted {
        for (to, msg) in outgoing {
            let mut errs = Vec::new();
            let msg_term = lower_expr_to_term(
                &msg.node,
                &local_env,
                &group_vars,
                &st.schemes,
                &mut errs,
            );
            for e in errs {
                record_lowering_incomplete(st, e);
            }
            conclusions.push(MsrFact::out(msg_term.clone()));
            st.horn_clauses.push(HornClause::fact(
                format!("horn_{rule_name}_out"),
                HornFact::Attacker(msg_term.clone()),
            ));
            let fnames = extract_msg_field_names(&msg.node);
            let fgroups =
                extract_msg_field_groups(&msg.node, &local_env, &group_vars, &st.schemes);
            let (pke_plaintext, pke_elem_origins) = extract_pending_pke_info(
                &msg.node,
                &local_pke_pt,
                &local_env,
                &group_vars,
                &st.schemes,
                &local_origin,
            );
            st.pending_in.entry(to.clone()).or_default().push(PendingMsg {
                from: party.to_string(),
                field_names: fnames,
                field_is_group: fgroups,
                pke_plaintext,
                pke_elem_origins,
                expected_shape: msg_term,
            });
        }

        // Emit next linear state fact carrying state variables
        let mut state_out_args = vec![Term::pub_const(next_step.to_string())];
        for v in &new_state_vars {
            state_out_args.push(Term::var(v));
        }
        conclusions.push(MsrFact::linear(format!("Step_{party}"), state_out_args));

        st.party_step.insert(party.to_string(), next_step);
        st.party_state_vars
            .insert(party.to_string(), new_state_vars);
        st.party_env.insert(party.to_string(), local_env);
        st.party_group_vars.insert(party.to_string(), group_vars);
        st.party_var_origin.insert(party.to_string(), local_origin);
        st.party_peer_vars.insert(party.to_string(), peer_vars);
    }

    // Bind `Ltk` premise whenever this rule references `ltk_var` in premises, actions, or conclusions.
    let ltk_used = premises
        .iter()
        .chain(actions.iter())
        .chain(conclusions.iter())
        .any(|f| fact_mentions_var(f, &ltk_var));
    if ltk_used {
        let already_bound = premises.iter().any(|p| {
            matches!(p, MsrFact::Persist(n, args) if n == "Ltk" && args.get(1) == Some(&Term::var(&ltk_var)))
        });
        if !already_bound {
            premises.push(MsrFact::persist(
                "Ltk",
                vec![Term::pub_const(party), Term::var(&ltk_var)],
            ));
        }
    }

    st.rules
        .push(MsrRule::new(rule_name, premises, actions, conclusions));
}

struct PartyLowerCtx<'a> {
    party: &'a str,
    ltk_var: &'a str,
    local_env: &'a mut BTreeMap<String, Term>,
    group_vars: &'a mut BTreeSet<String>,
    local_origin: &'a mut BTreeMap<String, (String, String)>,
    peer_vars: &'a mut BTreeMap<String, (String, String)>,
    local_pke_pt: &'a mut BTreeMap<String, (Term, Vec<Option<(String, String)>>)>,
    new_state_vars: &'a mut Vec<String>,
    unpacked_pke_targets: &'a BTreeSet<String>,
    premises: &'a mut Vec<MsrFact>,
    actions: &'a mut Vec<MsrFact>,
    conclusions: &'a mut Vec<MsrFact>,
    st: &'a mut LowerProtoState,
}

fn extract_pending_pke_info(
    msg_expr: &Expr,
    local_pke_pt: &BTreeMap<String, (Term, Vec<Option<(String, String)>>)>,
    local_env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    local_origin: &BTreeMap<String, (String, String)>,
) -> (Option<Term>, Vec<Option<(String, String)>>) {
    match msg_expr {
        Expr::Ident(id) => {
            if let Some((pt, origs)) = local_pke_pt.get(id) {
                return (Some(pt.clone()), origs.clone());
            }
            (None, Vec::new())
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            if tail_lc == "aenc" || tail_lc == "pke_enc" || tail_lc.contains("pke_enc") {
                if let Ok(resolved) = resolve_call_args_aead_flex(&name, args) {
                    if resolved.len() == 2 {
                        let mut _errs = Vec::new();
                        let pt_term = lower_expr_to_term(
                            resolved[1],
                            local_env,
                            group_vars,
                            schemes,
                            &mut _errs,
                        );
                        let origs = extract_pke_pt_origins(resolved[1], local_origin);
                        return (Some(pt_term), origs);
                    }
                }
            }
            (None, Vec::new())
        }
        _ => (None, Vec::new()),
    }
}

fn lower_party_stmts(stmts: &[Spanned<Stmt>], ctx: &mut PartyLowerCtx<'_>) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist } => {
                let dist_is_group = expr_dist_is_group(&dist.node);
                for ident in pattern_idents(pattern) {
                    let t = Term::var(&ident);
                    ctx.premises.push(MsrFact::fr(t.clone()));
                    ctx.local_env.insert(ident.clone(), t.clone());
                    ctx.local_origin
                        .insert(ident.clone(), (ctx.party.to_string(), ident.clone()));
                    if dist_is_group {
                        ctx.group_vars.insert(ident.clone());
                    }
                    if !ctx.new_state_vars.contains(&ident) {
                        ctx.new_state_vars.push(ident.clone());
                    }
                    if is_structural_secret(&ident, None, true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            t,
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                }
            }
            Stmt::Assign { pattern, ty, value } => {
                let idents = pattern_idents(pattern);
                if idents.len() == 1 && ctx.unpacked_pke_targets.contains(&idents[0]) {
                    continue;
                }
                let ty_is_secret = ty.as_ref().is_some_and(type_expr_is_secret);
                let ty_is_group = ty.as_ref().is_some_and(type_expr_is_group_elem);
                let is_inline_samp = matches!(value.node, Expr::InlineSample(_));
                // Detect keygen/encaps calls that introduce fresh secrets
                let callee_lc = match &value.node {
                    Expr::Call { callee, .. } => expr_callee_name(&callee.node).to_lowercase(),
                    _ => String::new(),
                };
                if callee_lc.contains("keygen") && idents.len() == 2 {
                    let pk_name = &idents[0];
                    let sk_name = &idents[1];
                    ctx.premises.push(MsrFact::fr(Term::var(sk_name)));
                    ctx.local_env.insert(sk_name.clone(), Term::var(sk_name));
                    ctx.local_env
                        .insert(pk_name.clone(), Term::pk(Term::var(sk_name)));
                    ctx.local_origin
                        .insert(sk_name.clone(), (ctx.party.to_string(), sk_name.clone()));
                    if !ctx.new_state_vars.contains(sk_name) {
                        ctx.new_state_vars.push(sk_name.clone());
                    }
                    if is_structural_secret(sk_name, ty.as_ref(), true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            Term::var(sk_name),
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else if callee_lc.contains("encaps") && idents.len() == 2 {
                    let ct_name = &idents[0];
                    let ss_name = &idents[1];
                    let pk_arg = match &value.node {
                        Expr::Call { callee, args, .. } if !args.is_empty() => {
                            let name = expr_callee_name(&callee.node);
                            let mut errs = Vec::new();
                            let t = match resolve_call_args_aead_flex(&name, args) {
                                Ok(resolved) => {
                                    if resolved.len() != 1 {
                                        errs.push(format!(
                                            "`{name}` expects 1 pk argument in symbolic MSR lowering, got {}",
                                            resolved.len()
                                        ));
                                    }
                                    if let Some(first) = resolved.first() {
                                        lower_expr_to_term(
                                            first,
                                            ctx.local_env,
                                            ctx.group_vars,
                                            &ctx.st.schemes,
                                            &mut errs,
                                        )
                                    } else {
                                        Term::pk(Term::var(ctx.ltk_var))
                                    }
                                }
                                Err(err) => {
                                    errs.push(err);
                                    Term::pk(Term::var(ctx.ltk_var))
                                }
                            };
                            for e in errs {
                                record_lowering_incomplete(ctx.st, e);
                            }
                            t
                        }
                        _ => Term::pk(Term::var(ctx.ltk_var)),
                    };
                    ctx.premises.push(MsrFact::fr(Term::var(ss_name)));
                    ctx.local_env.insert(ss_name.clone(), Term::var(ss_name));
                    ctx.local_env
                        .insert(ct_name.clone(), Term::aenc(Term::var(ss_name), pk_arg));
                    ctx.local_origin
                        .insert(ss_name.clone(), (ctx.party.to_string(), ss_name.clone()));
                    if !ctx.new_state_vars.contains(ss_name) {
                        ctx.new_state_vars.push(ss_name.clone());
                    }
                    if is_structural_secret(ss_name, ty.as_ref(), true, &ctx.st.secret_info) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            Term::var(ss_name),
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else if idents.len() == 1 {
                    let v = &idents[0];
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    if let (Some(pt), origs) = extract_pending_pke_info(
                        &value.node,
                        ctx.local_pke_pt,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        ctx.local_origin,
                    ) {
                        ctx.local_pke_pt.insert(v.clone(), (pt, origs));
                    }
                    if ty_is_group || is_group_elem_term(&t, ctx.group_vars) {
                        ctx.group_vars.insert(v.clone());
                    }
                    ctx.local_env.insert(v.clone(), t.clone());
                    if is_structural_secret(
                        v,
                        if ty_is_secret { ty.as_ref() } else { None },
                        is_inline_samp,
                        &ctx.st.secret_info,
                    ) {
                        let mal = ctx.st.threat_is_malicious;
                        let pke = ctx.st.uses_party_pke;
                        emit_secret_action(
                            t,
                            ctx.peer_vars,
                            mal,
                            pke,
                            ctx.st,
                            ctx.actions,
                            ctx.conclusions,
                        );
                    }
                } else {
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    let total = idents.len();
                    for (idx, v) in idents.iter().enumerate() {
                        let proj = tuple_project_term(t.clone(), idx, total);
                        if is_group_elem_term(&proj, ctx.group_vars) {
                            ctx.group_vars.insert(v.clone());
                        }
                        ctx.local_env.insert(v.clone(), proj.clone());
                        if is_structural_secret(v, ty.as_ref(), is_inline_samp, &ctx.st.secret_info) {
                            let mal = ctx.st.threat_is_malicious;
                            let pke = ctx.st.uses_party_pke;
                            emit_secret_action(
                                proj,
                                ctx.peer_vars,
                                mal,
                                pke,
                                ctx.st,
                                ctx.actions,
                                ctx.conclusions,
                            );
                        }
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                ctx.st.has_verify = true;
                let mut errs = Vec::new();
                let cond_term = lower_expr_to_term(
                    &cond.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                match eval_const_bool(&cond.node) {
                    Some(true) => {
                        ctx.actions.push(MsrFact::action(
                            "Verified",
                            vec![Term::pub_const(ctx.party), cond_term],
                        ));
                    }
                    Some(false) => {
                        ctx.actions.push(MsrFact::action(
                            "Aborted",
                            vec![Term::pub_const(ctx.party), cond_term],
                        ));
                        return true;
                    }
                    None => {
                        record_lowering_incomplete(
                            ctx.st,
                            "non-trivial runtime `verify`/`assert` guard is not statically decidable in symbolic MSR lowering",
                        );
                    }
                }
            }
            Stmt::Abort(_) => {
                ctx.actions.push(MsrFact::action(
                    "Aborted",
                    vec![Term::pub_const(ctx.party)],
                ));
                return true;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool(&cond.node) {
                Some(true) => {
                    if lower_party_stmts(then_branch, ctx) {
                        return true;
                    }
                }
                Some(false) => {
                    if let Some(eb) = else_branch {
                        if lower_party_stmts(eb, ctx) {
                            return true;
                        }
                    }
                }
                None => {
                    record_lowering_incomplete(
                        ctx.st,
                        "non-trivial runtime `if` condition cannot be statically decided in symbolic MSR lowering",
                    );
                }
            },
            Stmt::Match { .. } | Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => {
                record_lowering_incomplete(
                    ctx.st,
                    "unsupported control-flow statement (`match`/`for`/`while`/`loop`) in symbolic MSR party block",
                );
            }
            Stmt::Leak(args) => {
                for a in args {
                    let mut errs = Vec::new();
                    let t = lower_expr_to_term(
                        &a.value.node,
                        ctx.local_env,
                        ctx.group_vars,
                        &ctx.st.schemes,
                        &mut errs,
                    );
                    for e in errs {
                        record_lowering_incomplete(ctx.st, e);
                    }
                    ctx.conclusions.push(MsrFact::out(t));
                }
            }
            Stmt::Send { msg, to } => {
                let mut errs = Vec::new();
                let t = lower_expr_to_term(
                    &msg.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                ctx.conclusions.push(MsrFact::out(t.clone()));
                let fnames = extract_msg_field_names(&msg.node);
                let fgroups = extract_msg_field_groups(
                    &msg.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                );
                let (pke_plaintext, pke_elem_origins) = extract_pending_pke_info(
                    &msg.node,
                    ctx.local_pke_pt,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    ctx.local_origin,
                );
                ctx.st
                    .pending_in
                    .entry(to.clone())
                    .or_default()
                    .push(PendingMsg {
                        from: ctx.party.to_string(),
                        field_names: fnames,
                        field_is_group: fgroups,
                        pke_plaintext,
                        pke_elem_origins,
                        expected_shape: t,
                    });
            }
            Stmt::Output(expr) => {
                let mut errs = Vec::new();
                let t = lower_expr_to_term(
                    &expr.node,
                    ctx.local_env,
                    ctx.group_vars,
                    &ctx.st.schemes,
                    &mut errs,
                );
                for e in errs {
                    record_lowering_incomplete(ctx.st, e);
                }
                ctx.actions.push(MsrFact::action(
                    "Output",
                    vec![Term::pub_const(ctx.party), t],
                ));
            }
            _ => {}
        }
    }
    false
}

fn fact_mentions_var(fact: &MsrFact, var_name: &str) -> bool {
    match fact {
        MsrFact::Fr(t) | MsrFact::Out(t) | MsrFact::In(t) | MsrFact::K(t) => {
            t.contains_var(var_name)
        }
        MsrFact::Linear(_, args) | MsrFact::Persist(_, args) | MsrFact::Action(_, args) => {
            args.iter().any(|a| a.contains_var(var_name))
        }
    }
}

fn pattern_idents(pat: &Pattern) -> Vec<String> {
    match pat {
        Pattern::Ident(s) => vec![s.clone()],
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().flat_map(pattern_idents).collect()
        }
        Pattern::Wildcard | Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Literal(_) => {
            Vec::new()
        }
    }
}

fn extract_msg_field_names(expr: &Expr) -> Vec<String> {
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

fn tuple_project_term(base: Term, idx: usize, total: usize) -> Term {
    let mut cur = base;
    for _ in 0..idx {
        cur = Term::snd(cur).normalize();
    }
    if idx + 1 < total {
        cur = Term::fst(cur).normalize();
    }
    cur
}

fn hex_encode_bytes(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for b in bs {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn type_expr_is_secret(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let hit = path.iter().any(|seg| {
                let lc = seg.to_lowercase();
                matches!(
                    lc.as_str(),
                    "secret"
                        | "secretkey"
                        | "privatekey"
                        | "signingkey"
                        | "symkey"
                        | "kemsecretkey"
                        | "key"
                )
            });
            let is_public = path.iter().any(|seg| {
                let lc = seg.to_lowercase();
                matches!(lc.as_str(), "publickey" | "verifyingkey" | "pubkey")
            });
            (hit && !is_public)
                || args.iter().any(|a| match a {
                    proofoven_syntax::TypeArg::Type(inner) => type_expr_is_secret(inner),
                    proofoven_syntax::TypeArg::Expr(_)
                    | proofoven_syntax::TypeArg::Named { .. }
                    | proofoven_syntax::TypeArg::Star => false,
                })
        }
        TypeExpr::Share { .. } => true,
        TypeExpr::Array { elem, .. } => type_expr_is_secret(elem),
        TypeExpr::Tuple(elems) => elems.iter().any(type_expr_is_secret),
        _ => false,
    }
}

fn type_expr_is_group_elem(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            if let Some(last) = path.last() {
                let last_lc = last.to_lowercase();
                if matches!(last_lc.as_str(), "groupelem" | "ecpoint" | "curvepoint" | "point") {
                    return true;
                }
                if last == "Elem" && path.len() >= 2 {
                    let g = &path[path.len() - 2];
                    return g == "G" || g == "G1" || g == "G2" || g == "GT" || g.ends_with("Group");
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_dist_is_group(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(id) => matches!(id.as_str(), "G" | "G1" | "G2" | "GT"),
        Expr::Field { base, field } => {
            field == "Elem"
                && matches!(&base.node, Expr::Ident(id) if matches!(id.as_str(), "G" | "G1" | "G2" | "GT"))
        }
        _ => false,
    }
}

fn is_group_elem_term(term: &Term, group_vars: &BTreeSet<String>) -> bool {
    match term {
        Term::Pub(s) => s == "G" || s == "g",
        Term::DhExp(_, _) => true,
        Term::App(name, _) if name == "pair_e" => true,
        Term::Var(v) => group_vars.contains(v),
        _ => false,
    }
}

fn extract_msg_field_groups(
    expr: &Expr,
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
) -> Vec<bool> {
    let mut _errs = Vec::new();
    match expr {
        Expr::Ident(id) => {
            let is_g = group_vars.contains(id)
                || env
                    .get(id)
                    .is_some_and(|t| is_group_elem_term(t, group_vars));
            vec![is_g]
        }
        Expr::Tuple(elems) => elems
            .iter()
            .map(|e| {
                let t = lower_expr_to_term(&e.node, env, group_vars, schemes, &mut _errs);
                is_group_elem_term(&t, group_vars)
                    || matches!(&e.node, Expr::Ident(id) if group_vars.contains(id))
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn collect_structural_secret_info_proto(
    stmts: &[Spanned<ProtoStmt>],
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_structural_secret_info_proto(body, parties, info)
            }
            ProtoStmt::PartyBlock { body, .. } => {
                collect_structural_secret_info_stmts(body, parties, info)
            }
            ProtoStmt::SendArrow { msg, .. } => {
                collect_expr_key_and_declass(&msg.node, parties, info)
            }
            ProtoStmt::OnHandler { body, .. } => {
                collect_structural_secret_info_stmts(body, parties, info)
            }
            ProtoStmt::Stmt(s) => collect_structural_secret_info_stmt(s, parties, info),
            ProtoStmt::State(binds) => {
                for (_, e) in binds {
                    collect_expr_key_and_declass(&e.node, parties, info);
                }
            }
        }
    }
}

fn collect_structural_secret_info_stmts(
    stmts: &[Spanned<Stmt>],
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    for s in stmts {
        collect_structural_secret_info_stmt(&s.node, parties, info);
    }
}

fn collect_structural_secret_info_stmt(
    stmt: &Stmt,
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let idents = pattern_idents(pattern);
            if ty.as_ref().is_some_and(type_expr_is_secret) {
                info.explicit_secret_vars.extend(idents.iter().cloned());
            }
            if let Expr::Call { callee, .. } = &value.node {
                let lc = expr_callee_name(&callee.node).to_lowercase();
                if (lc.contains("keygen") || lc.contains("encaps")) && idents.len() == 2 {
                    info.explicit_secret_vars.insert(idents[1].clone());
                }
            }
            collect_expr_key_and_declass(&value.node, parties, info);
        }
        Stmt::Send { msg, .. } | Stmt::Output(msg) => {
            collect_expr_key_and_declass(&msg.node, parties, info);
        }
        Stmt::Leak(args) => {
            for a in args {
                collect_all_expr_idents(&a.value.node, &mut info.leaked_vars);
                collect_expr_key_and_declass(&a.value.node, parties, info);
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_structural_secret_info_stmts(then_branch, parties, info);
            if let Some(eb) = else_branch {
                collect_structural_secret_info_stmts(eb, parties, info);
            }
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_key_and_declass(&iter.node, parties, info);
            collect_structural_secret_info_stmts(body, parties, info);
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_structural_secret_info_stmts(body, parties, info);
        }
        Stmt::Loop { body } => collect_structural_secret_info_stmts(body, parties, info),
        Stmt::Match { scrutinee, arms } => {
            collect_expr_key_and_declass(&scrutinee.node, parties, info);
            for (_, body) in arms {
                collect_structural_secret_info_stmts(body, parties, info);
            }
        }
        Stmt::Expr(e) | Stmt::Return(Some(e)) | Stmt::Yield(e) => {
            collect_expr_key_and_declass(&e.node, parties, info);
        }
        Stmt::Deliver { msg, .. } => collect_expr_key_and_declass(&msg.node, parties, info),
        _ => {}
    }
}

fn collect_all_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_all_expr_idents(&x.node, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_all_expr_idents(&lhs.node, out);
            collect_all_expr_idents(&rhs.node, out);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) => {
            collect_all_expr_idents(&expr.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_all_expr_idents(&callee.node, out);
            for a in args {
                collect_all_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_all_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_all_expr_idents(&base.node, out);
            collect_all_expr_idents(&index.node, out);
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_all_expr_idents(&cond.node, out);
            collect_all_expr_idents(&then_expr.node, out);
            collect_all_expr_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_expr_key_and_declass(
    expr: &Expr,
    parties: &[String],
    info: &mut StructuralSecretInfo,
) {
    match expr {
        Expr::Ident(id) => {
            if let Some(owner) = match_key_owner(id, "pk_", parties) {
                info.pke_parties.insert(owner);
            } else if let Some(owner) = match_key_owner(id, "sk_", parties) {
                info.pke_parties.insert(owner);
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let lc = name.to_lowercase();
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            match resolve_call_args_aead_flex(&name, args) {
                Ok(resolved) => {
                    if tail_lc == "declassify" {
                        for a in resolved {
                            collect_all_expr_idents(a, &mut info.declassified_vars);
                        }
                    } else {
                        let is_senc_sdec = tail_lc == "senc" || tail_lc == "sdec";
                        let is_aead_enc_dec = matches!(
                            tail_lc.as_str(),
                            "encrypt"
                                | "decrypt"
                                | "aead_enc"
                                | "aead_dec"
                                | "aead_encrypt"
                                | "aead_decrypt"
                                | "aes_gcm_enc"
                                | "aes_gcm_dec"
                        ) && !lc.contains("otp")
                            && !lc.contains("xor");
                        let key_idx = if is_senc_sdec && resolved.len() == 2 {
                            Some(1)
                        } else if (is_senc_sdec || is_aead_enc_dec) && resolved.len() >= 2 {
                            Some(0)
                        } else if matches!(
                            tail_lc.as_str(),
                            "sign" | "ds_sign" | "pke_dec" | "adec"
                        ) && resolved.len() >= 2
                        {
                            Some(0)
                        } else if tail_lc.contains("pke_dec") && resolved.len() >= 2 {
                            Some(0)
                        } else if tail_lc.contains("decaps") && resolved.len() >= 2 {
                            Some(0)
                        } else if matches!(
                            tail_lc.as_str(),
                            "hmac"
                                | "hmac_sha256"
                                | "kdf"
                                | "hkdf"
                                | "mac"
                                | "cmac"
                                | "gmac"
                                | "prf"
                        ) && resolved.len() >= 2
                        {
                            Some(0)
                        } else if tail_lc == "verify"
                            && classify_verify_owner_with_schemes(&name, &info.schemes)
                                == VerifyKind::Mac
                            && resolved.len() == 3
                        {
                            Some(0)
                        } else {
                            None
                        };
                        let nonce_idx = if (is_senc_sdec || is_aead_enc_dec)
                            && (resolved.len() == 3 || resolved.len() == 4)
                        {
                            Some(1)
                        } else {
                            None
                        };
                        if let Some(ki) = key_idx {
                            if let Some(Expr::Ident(id)) = resolved.get(ki).copied() {
                                info.key_slot_vars.insert(id.clone());
                            }
                        }
                        if let Some(ni) = nonce_idx {
                            if let Some(Expr::Ident(id)) = resolved.get(ni).copied() {
                                info.nonce_slot_vars.insert(id.clone());
                            }
                        }
                    }
                }
                Err(err) => {
                    info.lowering_errors.push(err);
                }
            }
            for a in args {
                collect_expr_key_and_declass(&a.value.node, parties, info);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_key_and_declass(&lhs.node, parties, info);
            collect_expr_key_and_declass(&rhs.node, parties, info);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) => {
            collect_expr_key_and_declass(&expr.node, parties, info);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_key_and_declass(&x.node, parties, info);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_key_and_declass(&cond.node, parties, info);
            collect_expr_key_and_declass(&then_expr.node, parties, info);
            collect_expr_key_and_declass(&else_expr.node, parties, info);
        }
        Expr::Field { base, .. } => collect_expr_key_and_declass(&base.node, parties, info),
        Expr::Index { base, index } => {
            collect_expr_key_and_declass(&base.node, parties, info);
            collect_expr_key_and_declass(&index.node, parties, info);
        }
        _ => {}
    }
}

fn is_structural_secret(
    name: &str,
    ty: Option<&TypeExpr>,
    is_sampled: bool,
    info: &StructuralSecretInfo,
) -> bool {
    let is_legacy = is_secret_var_name(name);
    let is_typed_secret = ty.is_some_and(type_expr_is_secret);
    let is_explicit = info.explicit_secret_vars.contains(name);
    let is_key_slot = info.key_slot_vars.contains(name);
    let is_leaked = info.leaked_vars.contains(name);
    let is_declassified = info.declassified_vars.contains(name);
    let is_secret_class = is_legacy || is_typed_secret || is_explicit || is_key_slot || is_leaked;
    let is_public_nonce = info.nonce_slot_vars.contains(name) && !is_secret_class;
    is_secret_class || (is_sampled && !is_public_nonce && !is_declassified)
}

fn is_secret_var_name(name: &str) -> bool {
    let lc = name.to_lowercase();
    lc == "sk"
        || lc.starts_with("sk_")
        || lc.starts_with("k_")
        || lc == "priv"
        || lc.starts_with("priv_")
        || lc.starts_with("private")
        || lc == "seckey"
        || lc.starts_with("seckey_")
        || lc == "skey"
        || lc.starts_with("skey_")
        || lc.contains("signing_key")
        || lc.contains("secret")
        || lc.contains("k_sess")
        || lc.contains("session_key")
        || lc.contains("shared_key")
        || lc.contains("shared_secret")
        || lc == "k_ab"
        || lc == "epoch_key"
        || lc == "msg_key"
        || lc == "mk"
}

fn expr_callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_callee_name(&base.node)),
        _ => "call".to_string(),
    }
}

fn resolve_and_lower_call_args(
    name: &str,
    args: &[CallArg],
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    lowering_errors: &mut Vec<String>,
) -> Option<Vec<Term>> {
    match resolve_call_args_aead_flex(name, args) {
        Ok(resolved) => Some(
            resolved
                .into_iter()
                .map(|e| lower_expr_to_term(e, env, group_vars, schemes, lowering_errors))
                .collect(),
        ),
        Err(err) => {
            lowering_errors.push(err);
            None
        }
    }
}

fn lower_expr_to_term(
    expr: &Expr,
    env: &BTreeMap<String, Term>,
    group_vars: &BTreeSet<String>,
    schemes: &BTreeMap<String, SchemeKind>,
    lowering_errors: &mut Vec<String>,
) -> Term {
    match expr {
        Expr::Ident(id) => env
            .get(id)
            .cloned()
            .unwrap_or_else(|| Term::pub_const(id.clone())),
        Expr::Int(n) => Term::pub_const(n.to_string()),
        Expr::BigInt(s) => Term::pub_const(s.clone()),
        Expr::Float(f) => Term::pub_const(f.to_string()),
        Expr::Bool(b) => Term::pub_const(b.to_string()),
        Expr::Str(s) => Term::pub_const(s.clone()),
        Expr::Bits { raw, .. } => Term::pub_const(raw.clone()),
        Expr::HexBytes(bs) => Term::pub_const(format!("hex_{}", hex_encode_bytes(bs))),
        Expr::Tuple(elems) => Term::tuple(
            elems
                .iter()
                .map(|e| lower_expr_to_term(&e.node, env, group_vars, schemes, lowering_errors))
                .collect(),
        ),
        Expr::Binary { op, lhs, rhs } => {
            let l = lower_expr_to_term(&lhs.node, env, group_vars, schemes, lowering_errors);
            let r = lower_expr_to_term(&rhs.node, env, group_vars, schemes, lowering_errors);
            match op {
                BinOp::Xor => Term::xor(l, r).normalize(),
                BinOp::Pow => Term::dh_exp(l, r).normalize(),
                BinOp::Mul => {
                    // Structural group-element check (no variable-name letter heuristics)
                    if is_group_elem_term(&r, group_vars) {
                        Term::dh_exp(r, l).normalize()
                    } else if is_group_elem_term(&l, group_vars) {
                        Term::dh_exp(l, r).normalize()
                    } else {
                        Term::app("mul", vec![l, r])
                    }
                }
                BinOp::Concat => Term::pair(l, r),
                BinOp::Eq => Term::app("eq", vec![l, r]),
                _ => Term::app(format!("{op:?}").to_lowercase(), vec![l, r]),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = expr_callee_name(&callee.node);
            let lc = name.to_lowercase();
            let tail_lc = name.rsplit('.').next().unwrap_or(&name).to_ascii_lowercase();
            let Some(lowered) = resolve_and_lower_call_args(
                &name,
                args,
                env,
                group_vars,
                schemes,
                lowering_errors,
            ) else {
                let raw: Vec<Term> = args
                    .iter()
                    .map(|a| {
                        lower_expr_to_term(&a.value.node, env, group_vars, schemes, lowering_errors)
                    })
                    .collect();
                return Term::app(name, raw);
            };
            if matches!(
                tail_lc.as_str(),
                "verifysig" | "verify_sig" | "ds_verify" | "verify"
            ) {
                match classify_verify_owner_with_schemes(&name, schemes) {
                    VerifyKind::Signature => {
                        if lowered.len() == 3 {
                            // Surface convention: VerifySig(pk, msg, sig) -> Term::verify_sig(sig, msg, pk)
                            Term::verify_sig(
                                lowered[2].clone(),
                                lowered[1].clone(),
                                lowered[0].clone(),
                            )
                            .normalize()
                        } else {
                            lowering_errors.push(format!(
                                "signature verify `{name}` expects 3 arguments, got {}",
                                lowered.len()
                            ));
                            Term::app(name, lowered)
                        }
                    }
                    VerifyKind::Mac => {
                        if lowered.len() == 3 {
                            // Surface convention: MAC.verify(key, msg, tag)
                            Term::app(
                                "mac_verify",
                                vec![
                                    Term::kdf(vec![lowered[0].clone(), lowered[1].clone()]),
                                    lowered[2].clone(),
                                ],
                            )
                        } else {
                            lowering_errors.push(format!(
                                "MAC verify `{name}` expects 3 arguments, got {}",
                                lowered.len()
                            ));
                            Term::app(name, lowered)
                        }
                    }
                    VerifyKind::Unknown => {
                        lowering_errors.push(format!(
                            "ambiguous or unknown verify callable `{name}` cannot be lowered to signature or MAC verification"
                        ));
                        Term::app(name, lowered)
                    }
                }
            } else if matches!(
                tail_lc.as_str(),
                "hmac" | "hmac_sha256" | "kdf" | "hkdf" | "mac" | "cmac" | "gmac" | "prf"
            ) || lc.contains("kdf")
                || lc.contains("hmac")
            {
                Term::kdf(lowered)
            } else if tail_lc == "h"
                || lc.contains("sha256")
                || lc.contains("hash")
                || lc.contains("blake3")
            {
                Term::hash(Term::tuple(lowered))
            } else if tail_lc == "senc" {
                match lowered.as_slice() {
                    [pt, k] => Term::senc(pt.clone(), k.clone()),
                    [k, nonce, pt] => {
                        Term::senc(pt.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                    }
                    [k, nonce, aad, pt] => Term::senc(
                        pt.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    ),
                    _ => Term::app(name, lowered),
                }
            } else if matches!(
                tail_lc.as_str(),
                "encrypt" | "aead_enc" | "aead_encrypt" | "aes_gcm_enc"
            ) {
                match lowered.as_slice() {
                    [k, pt] => Term::senc(pt.clone(), k.clone()),
                    [k, nonce, pt] => {
                        Term::senc(pt.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                    }
                    [k, nonce, aad, pt] => Term::senc(
                        pt.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    ),
                    _ => Term::app(name, lowered),
                }
            } else if tail_lc == "sdec" {
                match lowered.as_slice() {
                    [ct, k] => Term::sdec(ct.clone(), k.clone()).normalize(),
                    [k, nonce, ct] => {
                        Term::sdec(ct.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                            .normalize()
                    }
                    [k, nonce, aad, ct, ..] => Term::sdec(
                        ct.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    )
                    .normalize(),
                    _ => Term::app(name, lowered),
                }
            } else if matches!(
                tail_lc.as_str(),
                "decrypt" | "aead_dec" | "aead_decrypt" | "aes_gcm_dec"
            ) {
                match lowered.as_slice() {
                    [k, ct] => Term::sdec(ct.clone(), k.clone()).normalize(),
                    [k, nonce, ct] => {
                        Term::sdec(ct.clone(), Term::kdf(vec![k.clone(), nonce.clone()]))
                            .normalize()
                    }
                    [k, nonce, aad, ct, ..] => Term::sdec(
                        ct.clone(),
                        Term::kdf(vec![k.clone(), Term::pair(nonce.clone(), aad.clone())]),
                    )
                    .normalize(),
                    _ => Term::app(name, lowered),
                }
            } else if tail_lc == "aenc" || tail_lc == "pke_enc" || lc.contains("pke_enc") {
                if lowered.len() == 2 {
                    // Surface convention: PKE_Enc/aenc(pk, msg) -> Term::aenc(msg, pk)
                    Term::aenc(lowered[1].clone(), lowered[0].clone())
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "adec"
                || tail_lc == "pke_dec"
                || lc.contains("pke_dec")
                || lc.contains("decaps")
            {
                if lowered.len() == 2 {
                    // Surface convention: PKE_Dec/adec/decaps(sk, ct) -> Term::adec(ct, sk)
                    Term::adec(lowered[1].clone(), lowered[0].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "sign" || tail_lc == "ds_sign" {
                if lowered.len() == 2 {
                    // Surface convention: Sign(sk, msg) -> Term::sign(msg, sk)
                    Term::sign(lowered[1].clone(), lowered[0].clone())
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "open_sig" {
                if lowered.len() == 2 {
                    Term::open_sig(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "pk" || tail_lc == "pubkey" {
                if let Some(a) = lowered.into_iter().next() {
                    Term::pk(a)
                } else {
                    Term::app(name, Vec::new())
                }
            } else if tail_lc == "exp" || tail_lc == "dh" || tail_lc == "dh_exp" || tail_lc == "modpow" {
                if lowered.len() >= 2 {
                    Term::dh_exp(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "pair_e" || tail_lc == "pairing" {
                if lowered.len() >= 2 {
                    Term::pair_e(lowered[0].clone(), lowered[1].clone()).normalize()
                } else {
                    Term::app(name, lowered)
                }
            } else if tail_lc == "declassify" && lowered.len() == 1 {
                lowered[0].clone()
            } else {
                Term::app(name, lowered)
            }
        }
        Expr::Field { base, field } => Term::app(
            format!("field_{field}"),
            vec![lower_expr_to_term(
                &base.node,
                env,
                group_vars,
                schemes,
                lowering_errors,
            )],
        ),
        _ => {
            lowering_errors.push(format!(
                "unsupported expression in symbolic MSR lowering: {expr:?}"
            ));
            Term::pub_const("expr")
        }
    }
}
