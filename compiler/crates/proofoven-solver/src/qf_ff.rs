//! Pure-Rust Finite-Field (`QF_FF`) Polynomial System Solver over `F_p`.
//!
//! Provides sparse multivariate polynomials in `grevlex` monomial order,
//! bounded Buchberger Gröbner basis computation (with Buchberger's first
//! criterion and exact Hilbert Nullstellensatz `1 in G` UNSAT detection),
//! univariate root finding over `F_p` via exact polynomial GCD + deterministic
//! Cantor-Zassenhaus splitting, recursive back-substitution, and witness
//! uniqueness checking for nonlinear R1CS/PLONKish circuits.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

use crate::SolverBudget;

// ============================================================================
// Field Arithmetic over F_p
// ============================================================================

/// Reduce `a` into `[0, p)`.
pub fn mod_norm(a: &BigInt, p: &BigInt) -> BigInt {
    a.mod_floor(p)
}

pub fn mod_add(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    (a + b).mod_floor(p)
}

pub fn mod_sub(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    (a - b).mod_floor(p)
}

pub fn mod_mul(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    (a * b).mod_floor(p)
}

pub fn mod_neg(a: &BigInt, p: &BigInt) -> BigInt {
    (-a).mod_floor(p)
}

/// Modular inverse `a^{-1} mod p`, or `None` if `gcd(a, p) != 1`.
pub fn mod_inv(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let an = mod_norm(a, p);
    if an.is_zero() {
        return None;
    }
    let eg = an.extended_gcd(p);
    if eg.gcd.is_one() {
        Some(eg.x.mod_floor(p))
    } else {
        None
    }
}

// ============================================================================
// Monomial with Graded Reverse Lexicographic (`grevlex`) Order
// ============================================================================

/// Sparse monomial mapping variable names to positive exponents.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Monomial(pub BTreeMap<String, u32>);

impl Monomial {
    pub fn one() -> Self {
        Self(BTreeMap::new())
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut m = BTreeMap::new();
        m.insert(name.into(), 1);
        Self(m)
    }

    pub fn var_pow(name: impl Into<String>, exp: u32) -> Self {
        let mut m = BTreeMap::new();
        if exp > 0 {
            m.insert(name.into(), exp);
        }
        Self(m)
    }

    pub fn from_map(map: BTreeMap<String, u32>) -> Self {
        Self(map.into_iter().filter(|(_, e)| *e > 0).collect())
    }

    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    pub fn total_degree(&self) -> u32 {
        self.0.values().copied().sum()
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut out = self.0.clone();
        for (v, &e) in &other.0 {
            *out.entry(v.clone()).or_insert(0) += e;
        }
        Self(out)
    }

    pub fn lcm(&self, other: &Self) -> Self {
        let mut out = self.0.clone();
        for (v, &e) in &other.0 {
            out.entry(v.clone())
                .and_modify(|cur| {
                    if e > *cur {
                        *cur = e;
                    }
                })
                .or_insert(e);
        }
        Self(out)
    }

    /// Returns `true` iff `self` divides `other`.
    pub fn divides(&self, other: &Self) -> bool {
        self.0
            .iter()
            .all(|(v, &e)| other.0.get(v).copied().unwrap_or(0) >= e)
    }

    /// Exact quotient `self / divisor`, or `None` if `divisor` does not divide `self`.
    pub fn div_exact(&self, divisor: &Self) -> Option<Self> {
        if !divisor.divides(self) {
            return None;
        }
        let mut out = self.0.clone();
        for (v, &e) in &divisor.0 {
            let cur = out.get_mut(v)?;
            *cur -= e;
            if *cur == 0 {
                out.remove(v);
            }
        }
        Some(Self(out))
    }

    /// Returns `true` iff `self` and `other` share no variables (`gcd == 1`).
    pub fn is_coprime(&self, other: &Self) -> bool {
        self.0.keys().all(|v| !other.0.contains_key(v))
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Graded reverse lexicographic (`grevlex`) monomial ordering:
/// 1. Higher total degree is greater.
/// 2. On ties, scan variables from lexicographically largest to smallest;
///    the first variable where exponents differ has the *smaller* exponent
///    win (be greater).
impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> Ordering {
        let deg_cmp = self.total_degree().cmp(&other.total_degree());
        if deg_cmp != Ordering::Equal {
            return deg_cmp;
        }
        let mut it_a = self.0.iter().rev().peekable();
        let mut it_b = other.0.iter().rev().peekable();
        loop {
            match (it_a.peek(), it_b.peek()) {
                (None, None) => return Ordering::Equal,
                (Some(_), None) => {
                    // `self` has a positive exponent on a variable where `other` has 0.
                    // In grevlex, smaller exponent (0) is GREATER => self < other.
                    return Ordering::Less;
                }
                (None, Some(_)) => {
                    return Ordering::Greater;
                }
                (Some(&(va, &ea)), Some(&(vb, &eb))) => match va.cmp(vb) {
                    Ordering::Greater => {
                        // `va` is larger than any remaining var in `other`, so `other` has 0.
                        return Ordering::Less;
                    }
                    Ordering::Less => {
                        return Ordering::Greater;
                    }
                    Ordering::Equal => {
                        if ea != eb {
                            // Smaller exponent is greater in grevlex.
                            return eb.cmp(&ea);
                        }
                        it_a.next();
                        it_b.next();
                    }
                },
            }
        }
    }
}

// ============================================================================
// Sparse Multivariate Polynomial over F_p (`FpPoly`)
// ============================================================================

/// Sparse multivariate polynomial over `F_p` with `grevlex` term ordering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FpPoly {
    pub terms: BTreeMap<Monomial, BigInt>,
    pub prime: BigInt,
}

impl FpPoly {
    pub fn zero(prime: BigInt) -> Self {
        Self {
            terms: BTreeMap::new(),
            prime,
        }
    }

    pub fn constant(c: BigInt, prime: BigInt) -> Self {
        let cn = mod_norm(&c, &prime);
        let mut terms = BTreeMap::new();
        if !cn.is_zero() {
            terms.insert(Monomial::one(), cn);
        }
        Self { terms, prime }
    }

    pub fn from_i64(c: i64, prime: BigInt) -> Self {
        Self::constant(BigInt::from(c), prime)
    }

    pub fn var(name: impl Into<String>, prime: BigInt) -> Self {
        let mut terms = BTreeMap::new();
        if prime > BigInt::one() {
            terms.insert(Monomial::var(name), BigInt::one());
        }
        Self { terms, prime }
    }

    pub fn from_terms(raw_terms: impl IntoIterator<Item = (Monomial, BigInt)>, prime: BigInt) -> Self {
        let mut terms: BTreeMap<Monomial, BigInt> = BTreeMap::new();
        for (m, c) in raw_terms {
            let cn = mod_norm(&c, &prime);
            if cn.is_zero() {
                continue;
            }
            let updated = match terms.get(&m) {
                Some(prev) => mod_add(prev, &cn, &prime),
                None => cn,
            };
            if updated.is_zero() {
                terms.remove(&m);
            } else {
                terms.insert(m, updated);
            }
        }
        Self { terms, prime }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn is_nonzero_constant(&self) -> bool {
        self.terms.len() == 1 && self.terms.contains_key(&Monomial::one())
    }

    pub fn total_degree(&self) -> u32 {
        self.terms
            .keys()
            .map(Monomial::total_degree)
            .max()
            .unwrap_or(0)
    }

    pub fn leading_term(&self) -> Option<(&Monomial, &BigInt)> {
        self.terms.iter().next_back()
    }

    pub fn make_monic(&self) -> Self {
        let Some((_, lc)) = self.leading_term() else {
            return self.clone();
        };
        if lc.is_one() {
            return self.clone();
        }
        let Some(inv) = mod_inv(lc, &self.prime) else {
            return self.clone();
        };
        self.scale(&inv)
    }

    pub fn scale(&self, c: &BigInt) -> Self {
        let cn = mod_norm(c, &self.prime);
        if cn.is_zero() {
            return Self::zero(self.prime.clone());
        }
        let mut terms = BTreeMap::new();
        for (m, coeff) in &self.terms {
            let nc = mod_mul(coeff, &cn, &self.prime);
            if !nc.is_zero() {
                terms.insert(m.clone(), nc);
            }
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn neg(&self) -> Self {
        let mut terms = BTreeMap::new();
        for (m, coeff) in &self.terms {
            terms.insert(m.clone(), mod_neg(coeff, &self.prime));
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.prime, other.prime, "FpPoly prime mismatch");
        let mut terms = self.terms.clone();
        for (m, c) in &other.terms {
            let updated = match terms.get(m) {
                Some(prev) => mod_add(prev, c, &self.prime),
                None => c.clone(),
            };
            if updated.is_zero() {
                terms.remove(m);
            } else {
                terms.insert(m.clone(), updated);
            }
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        assert_eq!(self.prime, other.prime, "FpPoly prime mismatch");
        let mut terms = self.terms.clone();
        for (m, c) in &other.terms {
            let updated = match terms.get(m) {
                Some(prev) => mod_sub(prev, c, &self.prime),
                None => mod_neg(c, &self.prime),
            };
            if updated.is_zero() {
                terms.remove(m);
            } else {
                terms.insert(m.clone(), updated);
            }
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn mul_term(&self, mono: &Monomial, coeff: &BigInt) -> Self {
        let cn = mod_norm(coeff, &self.prime);
        if cn.is_zero() || self.is_zero() {
            return Self::zero(self.prime.clone());
        }
        let mut terms = BTreeMap::new();
        for (m, c) in &self.terms {
            let nc = mod_mul(c, &cn, &self.prime);
            if !nc.is_zero() {
                terms.insert(m.mul(mono), nc);
            }
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        assert_eq!(self.prime, other.prime, "FpPoly prime mismatch");
        if self.is_zero() || other.is_zero() {
            return Self::zero(self.prime.clone());
        }
        let mut terms: BTreeMap<Monomial, BigInt> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let m = m1.mul(m2);
                let prod = mod_mul(c1, c2, &self.prime);
                let updated = match terms.get(&m) {
                    Some(prev) => mod_add(prev, &prod, &self.prime),
                    None => prod,
                };
                if updated.is_zero() {
                    terms.remove(&m);
                } else {
                    terms.insert(m, updated);
                }
            }
        }
        Self {
            terms,
            prime: self.prime.clone(),
        }
    }

    pub fn pow(&self, mut exp: u32) -> Self {
        let mut acc = Self::constant(BigInt::one(), self.prime.clone());
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }

    /// Evaluate the polynomial at a concrete assignment mod `p`.
    pub fn eval(&self, assignment: &BTreeMap<String, BigInt>) -> BigInt {
        let mut acc = BigInt::zero();
        for (m, c) in &self.terms {
            let mut term_val = c.clone();
            for (v, &e) in &m.0 {
                let v_val = assignment
                    .get(v)
                    .map(|x| mod_norm(x, &self.prime))
                    .unwrap_or_else(BigInt::zero);
                let pwr = v_val.modpow(&BigInt::from(e), &self.prime);
                term_val = mod_mul(&term_val, &pwr, &self.prime);
                if term_val.is_zero() {
                    break;
                }
            }
            acc = mod_add(&acc, &term_val, &self.prime);
        }
        acc
    }

    pub fn vars(&self) -> BTreeSet<String> {
        let mut vs = BTreeSet::new();
        for m in self.terms.keys() {
            for v in m.0.keys() {
                vs.insert(v.clone());
            }
        }
        vs
    }

    /// Partially substitute `var = val (mod p)`.
    pub fn substitute(&self, var: &str, val: &BigInt) -> Self {
        let vn = mod_norm(val, &self.prime);
        let mut raw = Vec::with_capacity(self.terms.len());
        for (m, c) in &self.terms {
            if let Some(&e) = m.0.get(var) {
                let factor = vn.modpow(&BigInt::from(e), &self.prime);
                let nc = mod_mul(c, &factor, &self.prime);
                if !nc.is_zero() {
                    let mut nm = m.0.clone();
                    nm.remove(var);
                    raw.push((Monomial(nm), nc));
                }
            } else {
                raw.push((m.clone(), c.clone()));
            }
        }
        Self::from_terms(raw, self.prime.clone())
    }

    /// Substitute multiple variables at once.
    pub fn substitute_many(&self, assign: &BTreeMap<String, BigInt>) -> Self {
        let mut cur = self.clone();
        for (v, val) in assign {
            cur = cur.substitute(v, val);
        }
        cur
    }

    /// Multivariate polynomial division `self = sum(q_i * divisors[i]) + rem`.
    pub fn div_rem(&self, divisors: &[FpPoly]) -> (Vec<FpPoly>, FpPoly) {
        let mut quotients: Vec<FpPoly> = (0..divisors.len())
            .map(|_| FpPoly::zero(self.prime.clone()))
            .collect();
        let mut remainder = FpPoly::zero(self.prime.clone());
        let mut p = self.clone();

        while let Some((lm_p, lc_p)) = p.leading_term().map(|(m, c)| (m.clone(), c.clone())) {
            let mut reduced = false;
            for (idx, d) in divisors.iter().enumerate() {
                if let Some((lm_d, lc_d)) = d.leading_term()
                    && let Some(q_mono) = lm_p.div_exact(lm_d)
                    && let Some(inv_lc_d) = mod_inv(lc_d, &self.prime)
                {
                    let q_coeff = mod_mul(&lc_p, &inv_lc_d, &self.prime);
                    let q_term = FpPoly::from_terms(
                        std::iter::once((q_mono.clone(), q_coeff.clone())),
                        self.prime.clone(),
                    );
                    quotients[idx] = quotients[idx].add(&q_term);
                    let subtrahend = d.mul_term(&q_mono, &q_coeff);
                    p = p.sub(&subtrahend);
                    reduced = true;
                    break;
                }
            }
            if !reduced {
                let lt = FpPoly::from_terms(
                    std::iter::once((lm_p.clone(), lc_p.clone())),
                    self.prime.clone(),
                );
                remainder = remainder.add(&lt);
                p.terms.remove(&lm_p);
            }
        }

        (quotients, remainder)
    }

    /// If this polynomial is univariate in some variable `x`, return `(x, coeffs)`
    /// where `coeffs[d]` is the coefficient of `x^d`.
    pub fn as_univariate(&self) -> Option<(String, Vec<BigInt>)> {
        let vs = self.vars();
        if vs.len() != 1 {
            return None;
        }
        let var = vs.into_iter().next()?;
        let deg = self.total_degree() as usize;
        let mut coeffs = vec![BigInt::zero(); deg + 1];
        for (m, c) in &self.terms {
            let e = m.0.get(&var).copied().unwrap_or(0) as usize;
            coeffs[e] = mod_add(&coeffs[e], c, &self.prime);
        }
        Some((var, coeffs))
    }
}

// ============================================================================
// Bounded Buchberger Gröbner Basis
// ============================================================================

/// Result of bounded Gröbner basis computation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GroebnerResult {
    Basis(Vec<FpPoly>),
    BudgetExceeded,
}

fn s_polynomial(f: &FpPoly, g: &FpPoly) -> FpPoly {
    let Some((lm_f, lc_f)) = f.leading_term() else {
        return FpPoly::zero(f.prime.clone());
    };
    let Some((lm_g, lc_g)) = g.leading_term() else {
        return FpPoly::zero(f.prime.clone());
    };
    let lcm = lm_f.lcm(lm_g);
    let mf = lcm.div_exact(lm_f).expect("lm_f divides lcm");
    let mg = lcm.div_exact(lm_g).expect("lm_g divides lcm");
    let inv_f = mod_inv(lc_f, &f.prime).expect("lc_f invertible mod prime");
    let inv_g = mod_inv(lc_g, &f.prime).expect("lc_g invertible mod prime");
    let tf = f.mul_term(&mf, &inv_f);
    let tg = g.mul_term(&mg, &inv_g);
    tf.sub(&tg)
}

/// Compute a reduced Gröbner basis for `polys` over `F_p` using Buchberger's
/// algorithm with Buchberger's first criterion (skipping coprime leading
/// monomials) and strict step, degree, and basis-size budgets.
///
/// If `1 in G` is detected at any point, immediately returns `Basis(vec![1])`
/// (an exact Hilbert Nullstellensatz certificate of unsatisfiability).
pub fn groebner_basis(
    polys: &[FpPoly],
    prime: &BigInt,
    budget: SolverBudget,
) -> GroebnerResult {
    let mut basis: Vec<FpPoly> = Vec::new();
    for p in polys {
        if p.is_zero() {
            continue;
        }
        let m = p.make_monic();
        if m.is_nonzero_constant() {
            return GroebnerResult::Basis(vec![FpPoly::constant(BigInt::one(), prime.clone())]);
        }
        if m.total_degree() > budget.max_degree {
            return GroebnerResult::BudgetExceeded;
        }
        basis.push(m);
    }

    if basis.len() > budget.max_basis_size {
        return GroebnerResult::BudgetExceeded;
    }

    // Critical pairs `(lcm_degree, i, j)` with `i < j`.
    let mut pairs: Vec<(u32, usize, usize)> = Vec::new();
    for i in 0..basis.len() {
        for j in (i + 1)..basis.len() {
            let (lm_i, _) = basis[i].leading_term().expect("non-zero");
            let (lm_j, _) = basis[j].leading_term().expect("non-zero");
            if !lm_i.is_coprime(lm_j) {
                pairs.push((lm_i.lcm(lm_j).total_degree(), i, j));
            }
        }
    }

    let mut steps = 0usize;
    let mut skipped_by_degree = false;

    while !pairs.is_empty() {
        if steps >= budget.max_steps {
            return GroebnerResult::BudgetExceeded;
        }

        // Normal selection strategy: pick pair with smallest LCM total degree.
        let best_idx = pairs
            .iter()
            .enumerate()
            .min_by_key(|&(_, &(deg, i, j))| (deg, i, j))
            .map(|(idx, _)| idx)
            .expect("non-empty pairs");
        let (lcm_deg, i, j) = pairs.swap_remove(best_idx);

        if lcm_deg > budget.max_degree {
            skipped_by_degree = true;
            continue;
        }

        steps += 1;
        let sp = s_polynomial(&basis[i], &basis[j]);
        if sp.is_zero() {
            continue;
        }
        let (_, rem) = sp.div_rem(&basis);
        if rem.is_zero() {
            continue;
        }

        let rem_monic = rem.make_monic();
        if rem_monic.is_nonzero_constant() {
            return GroebnerResult::Basis(vec![FpPoly::constant(BigInt::one(), prime.clone())]);
        }
        if rem_monic.total_degree() > budget.max_degree {
            return GroebnerResult::BudgetExceeded;
        }
        if basis.len() >= budget.max_basis_size {
            return GroebnerResult::BudgetExceeded;
        }

        let new_idx = basis.len();
        let (lm_new, _) = rem_monic.leading_term().expect("non-zero");
        for (k, gk) in basis.iter().enumerate() {
            let (lm_k, _) = gk.leading_term().expect("non-zero");
            if !lm_k.is_coprime(lm_new) {
                pairs.push((lm_k.lcm(lm_new).total_degree(), k, new_idx));
            }
        }
        basis.push(rem_monic);
    }

    if skipped_by_degree {
        return GroebnerResult::BudgetExceeded;
    }

    // Minimalize: remove generators whose leading monomial is divisible by another's.
    let mut minimal: Vec<FpPoly> = Vec::new();
    for i in 0..basis.len() {
        let (lm_i, _) = basis[i].leading_term().expect("non-zero");
        let redundant = basis.iter().enumerate().any(|(j, gj)| {
            if i == j {
                return false;
            }
            let (lm_j, _) = gj.leading_term().expect("non-zero");
            if lm_j == lm_i {
                j < i
            } else {
                lm_j.divides(lm_i)
            }
        });
        if !redundant {
            minimal.push(basis[i].clone());
        }
    }

    // Auto-reduce each generator modulo all other generators.
    let mut reduced: Vec<FpPoly> = minimal;
    for i in 0..reduced.len() {
        let others: Vec<FpPoly> = reduced
            .iter()
            .enumerate()
            .filter_map(|(j, g)| if j != i { Some(g.clone()) } else { None })
            .collect();
        let (_, r) = reduced[i].div_rem(&others);
        reduced[i] = r.make_monic();
    }
    reduced.retain(|g| !g.is_zero());

    GroebnerResult::Basis(reduced)
}

// ============================================================================
// Univariate Polynomial Arithmetic & Root Finding over F_p (Cantor-Zassenhaus)
// ============================================================================

fn uni_trim(mut a: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    for c in &mut a {
        *c = mod_norm(c, p);
    }
    while a.last().is_some_and(Zero::is_zero) {
        a.pop();
    }
    a
}

fn uni_monic(mut a: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    a = uni_trim(a, p);
    if let Some(lc) = a.last().cloned()
        && !lc.is_one()
        && let Some(inv) = mod_inv(&lc, p)
    {
        for c in &mut a {
            *c = mod_mul(c, &inv, p);
        }
    }
    a
}

fn uni_sub(a: &[BigInt], b: &[BigInt], p: &BigInt) -> Vec<BigInt> {
    let n = a.len().max(b.len());
    let mut out = vec![BigInt::zero(); n];
    for (i, slot) in out.iter_mut().enumerate() {
        let av = a.get(i).cloned().unwrap_or_else(BigInt::zero);
        let bv = b.get(i).cloned().unwrap_or_else(BigInt::zero);
        *slot = mod_sub(&av, &bv, p);
    }
    uni_trim(out, p)
}

fn uni_mul(a: &[BigInt], b: &[BigInt], p: &BigInt) -> Vec<BigInt> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if cb.is_zero() {
                continue;
            }
            let prod = mod_mul(ca, cb, p);
            out[i + j] = mod_add(&out[i + j], &prod, p);
        }
    }
    uni_trim(out, p)
}

fn uni_div_rem(a: &[BigInt], b: &[BigInt], p: &BigInt) -> (Vec<BigInt>, Vec<BigInt>) {
    let mut rem = uni_trim(a.to_vec(), p);
    let div = uni_trim(b.to_vec(), p);
    assert!(!div.is_empty(), "Univariate division by zero polynomial");
    if rem.len() < div.len() {
        return (Vec::new(), rem);
    }
    let inv_lc = mod_inv(div.last().expect("non-empty"), p).expect("lc invertible mod prime");
    let mut quot = vec![BigInt::zero(); rem.len() - div.len() + 1];
    while rem.len() >= div.len() {
        let shift = rem.len() - div.len();
        let coeff = mod_mul(rem.last().expect("non-empty"), &inv_lc, p);
        quot[shift] = coeff.clone();
        for (i, d) in div.iter().enumerate() {
            let sub_val = mod_mul(d, &coeff, p);
            rem[shift + i] = mod_sub(&rem[shift + i], &sub_val, p);
        }
        while rem.last().is_some_and(Zero::is_zero) {
            rem.pop();
        }
    }
    (uni_trim(quot, p), rem)
}

fn uni_gcd(mut a: Vec<BigInt>, mut b: Vec<BigInt>, p: &BigInt) -> Vec<BigInt> {
    a = uni_trim(a, p);
    b = uni_trim(b, p);
    while !b.is_empty() {
        let (_, r) = uni_div_rem(&a, &b, p);
        a = b;
        b = r;
    }
    uni_monic(a, p)
}

fn uni_pow_mod(base: &[BigInt], exp: &BigInt, modulus: &[BigInt], p: &BigInt) -> Vec<BigInt> {
    let mut result = vec![BigInt::one()];
    let (_, mut cur) = uni_div_rem(base, modulus, p);
    let bits = exp.bits();
    for bit_idx in 0..bits {
        if exp.bit(bit_idx) {
            let prod = uni_mul(&result, &cur, p);
            result = uni_div_rem(&prod, modulus, p).1;
        }
        let sq = uni_mul(&cur, &cur, p);
        cur = uni_div_rem(&sq, modulus, p).1;
    }
    result
}

fn uni_eval(f: &[BigInt], x: &BigInt, p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in f.iter().rev() {
        acc = mod_add(&mod_mul(&acc, x, p), c, p);
    }
    acc
}

/// Deterministic SplitMix64 PRNG for reproducible Cantor-Zassenhaus splitting.
struct DetRng {
    state: u64,
}

impl DetRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_mod(&mut self, p: &BigInt) -> BigInt {
        let words = ((p.bits() as usize) / 64) + 2;
        let mut acc = BigInt::zero();
        for _ in 0..words {
            acc = (acc << 64) + BigInt::from(self.next_u64());
        }
        mod_norm(&acc, p)
    }
}

/// Find all distinct roots in `F_p` of a univariate polynomial `coeffs[0] + coeffs[1]*x + ...`.
///
/// Uses exact polynomial GCD with `x^p - x` followed by deterministic
/// Cantor-Zassenhaus root splitting. Returns `None` only if `max_steps` is exceeded.
pub fn univariate_roots(
    coeffs: &[BigInt],
    prime: &BigInt,
    max_steps: usize,
) -> Option<Vec<BigInt>> {
    let f = uni_monic(coeffs.to_vec(), prime);
    if f.len() <= 1 {
        return Some(Vec::new());
    }
    if f.len() == 2 {
        return Some(vec![mod_neg(&f[0], prime)]);
    }

    // Special case p == 2.
    if *prime == BigInt::from(2) {
        let mut roots = Vec::new();
        for cand in [BigInt::zero(), BigInt::one()] {
            if uni_eval(&f, &cand, prime).is_zero() {
                roots.push(cand);
            }
        }
        return Some(roots);
    }

    // Compute g(x) = gcd(f(x), x^p - x mod f(x)), which is the product of all
    // distinct linear factors (x - r) with r in F_p.
    let x_poly = vec![BigInt::zero(), BigInt::one()];
    let xp_mod = uni_pow_mod(&x_poly, prime, &f, prime);
    let xp_minus_x = uni_sub(&xp_mod, &x_poly, prime);
    let g = uni_gcd(f, xp_minus_x, prime);

    if g.len() <= 1 {
        return Some(Vec::new());
    }

    let half_p_minus_1 = (prime - BigInt::one()) >> 1;
    let mut stack: Vec<Vec<BigInt>> = vec![g];
    let mut roots: Vec<BigInt> = Vec::new();
    let mut rng = DetRng::new(0x5052_4F4F_464F_5645); // "PROOFOVE"
    let mut steps = 0usize;

    while let Some(h) = stack.pop() {
        if h.len() <= 1 {
            continue;
        }
        if h.len() == 2 {
            roots.push(mod_neg(&h[0], prime));
            continue;
        }

        let mut split = false;
        while steps < max_steps {
            steps += 1;
            let a = rng.next_mod(prime);

            // Check if `a` itself is a root.
            if uni_eval(&h, &a, prime).is_zero() {
                let lin = vec![mod_neg(&a, prime), BigInt::one()];
                let (q, _) = uni_div_rem(&h, &lin, prime);
                roots.push(a);
                if q.len() > 1 {
                    stack.push(uni_monic(q, prime));
                }
                split = true;
                break;
            }

            // Compute gcd(h(x), (x + a)^((p-1)/2) - 1 mod h(x)).
            let x_plus_a = vec![a, BigInt::one()];
            let pwr = uni_pow_mod(&x_plus_a, &half_p_minus_1, &h, prime);
            let t = uni_sub(&pwr, &[BigInt::one()], prime);
            let d = uni_gcd(h.clone(), t, prime);
            if d.len() > 1 && d.len() < h.len() {
                let (q, _) = uni_div_rem(&h, &d, prime);
                stack.push(d);
                stack.push(uni_monic(q, prime));
                split = true;
                break;
            }
        }

        if !split {
            return None;
        }
    }

    roots.sort();
    roots.dedup();
    Some(roots)
}

// ============================================================================
// Multivariate `QF_FF` Solver & Witness Uniqueness Checker
// ============================================================================

/// Result of `solve_qfff`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QfFfResult {
    Sat(BTreeMap<String, BigInt>),
    Unsat,
    Unknown,
}

/// Result of `check_qfff_uniqueness`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UniquenessResult {
    /// No valid witness exists for the given public assignment.
    Unsat,
    /// Exactly one witness exists for `private_vars`.
    Unique(BTreeMap<String, BigInt>),
    /// Two concretely verified distinct witnesses exist (`witness1 != witness2` mod p).
    NonUnique {
        witness1: BTreeMap<String, BigInt>,
        witness2: BTreeMap<String, BigInt>,
    },
    /// Budget exceeded or indeterminate.
    Unknown,
}

fn verify_qfff_model(
    polys: &[FpPoly],
    model: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    let norm_model: BTreeMap<String, BigInt> = model
        .iter()
        .map(|(k, v)| (k.clone(), mod_norm(v, prime)))
        .collect();
    polys.iter().all(|p| p.eval(&norm_model).is_zero())
}

/// Find a linear equation `c * var + rest = 0` where `var` does not appear in `rest`,
/// returning `(var, -c^{-1} * rest)`.
fn find_linear_elimination(basis: &[FpPoly]) -> Option<(String, FpPoly)> {
    for p in basis {
        if p.terms.len() < 2 {
            continue;
        }
        // Check variables appearing in `p` with maximum degree 1 and alone in a single term.
        let vars = p.vars();
        for v in vars {
            let mut v_coeff: Option<BigInt> = None;
            let mut linear_ok = true;
            for (m, c) in &p.terms {
                if let Some(&e) = m.0.get(&v) {
                    if e == 1 && m.0.len() == 1 {
                        v_coeff = Some(c.clone());
                    } else {
                        linear_ok = false;
                        break;
                    }
                }
            }
            if linear_ok && let Some(vc) = v_coeff {
                let Some(inv) = mod_inv(&vc, &p.prime) else {
                    continue;
                };
                let neg_inv = mod_neg(&inv, &p.prime);
                let mut rest_terms = Vec::new();
                for (m, c) in &p.terms {
                    if !m.0.contains_key(&v) {
                        rest_terms.push((m.clone(), mod_mul(c, &neg_inv, &p.prime)));
                    }
                }
                let rhs = FpPoly::from_terms(rest_terms, p.prime.clone());
                return Some((v, rhs));
            }
        }
    }
    None
}

/// Substitute `var = expr` into `poly`, returning `None` if intermediate degree
/// exceeds `max_degree`.
fn substitute_poly(poly: &FpPoly, var: &str, expr: &FpPoly, max_degree: u32) -> Option<FpPoly> {
    let mut acc = FpPoly::zero(poly.prime.clone());
    for (m, c) in &poly.terms {
        if let Some(&e) = m.0.get(var) {
            let mut rem_map = m.0.clone();
            rem_map.remove(var);
            let rem_mono = Monomial(rem_map);
            let mut term = FpPoly::from_terms(
                std::iter::once((rem_mono, c.clone())),
                poly.prime.clone(),
            );
            let expr_pow = expr.pow(e);
            if term.total_degree() + expr_pow.total_degree() > max_degree {
                return None;
            }
            term = term.mul(&expr_pow);
            acc = acc.add(&term);
        } else {
            let term = FpPoly::from_terms(
                std::iter::once((m.clone(), c.clone())),
                poly.prime.clone(),
            );
            acc = acc.add(&term);
        }
    }
    Some(acc)
}

fn solve_qfff_inner(
    polys: &[FpPoly],
    all_vars: &BTreeSet<String>,
    prime: &BigInt,
    budget: SolverBudget,
    nodes_left: &mut usize,
) -> QfFfResult {
    if *nodes_left == 0 {
        return QfFfResult::Unknown;
    }
    *nodes_left -= 1;

    let basis = match groebner_basis(polys, prime, budget) {
        GroebnerResult::Basis(b) => b,
        GroebnerResult::BudgetExceeded => return QfFfResult::Unknown,
    };

    // 1. Exact Hilbert Nullstellensatz certificate: `1 in G` => UNSAT.
    if basis.iter().any(FpPoly::is_nonzero_constant) {
        return QfFfResult::Unsat;
    }

    // 2. Empty basis => every assignment is valid (assign remaining vars to 0).
    if basis.is_empty() {
        let mut model = BTreeMap::new();
        for v in all_vars {
            model.insert(v.clone(), BigInt::zero());
        }
        return QfFfResult::Sat(model);
    }

    // 3. Look for the lowest-degree univariate polynomial in `basis`.
    let mut best_uni: Option<(u32, String, Vec<BigInt>)> = None;
    for g in &basis {
        if let Some((var, coeffs)) = g.as_univariate() {
            let deg = g.total_degree();
            if best_uni.as_ref().is_none_or(|(bd, _, _)| deg < *bd) {
                best_uni = Some((deg, var, coeffs));
            }
        }
    }

    if let Some((_, var, coeffs)) = best_uni {
        let Some(roots) = univariate_roots(&coeffs, prime, budget.max_steps) else {
            return QfFfResult::Unknown;
        };
        if roots.is_empty() {
            return QfFfResult::Unsat;
        }
        let mut any_unknown = false;
        let mut rem_vars = all_vars.clone();
        rem_vars.remove(&var);
        for r in roots {
            let next_polys: Vec<FpPoly> = basis.iter().map(|g| g.substitute(&var, &r)).collect();
            match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
                QfFfResult::Sat(mut sub_model) => {
                    sub_model.insert(var, r);
                    return QfFfResult::Sat(sub_model);
                }
                QfFfResult::Unsat => {}
                QfFfResult::Unknown => {
                    any_unknown = true;
                }
            }
        }
        return if any_unknown {
            QfFfResult::Unknown
        } else {
            QfFfResult::Unsat
        };
    }

    // 4. Try linear elimination `v = rhs(other vars)` when no univariate poly is present.
    if let Some((var, rhs)) = find_linear_elimination(&basis) {
        let mut next_polys = Vec::with_capacity(basis.len());
        let mut ok = true;
        for g in &basis {
            match substitute_poly(g, &var, &rhs, budget.max_degree) {
                Some(sub) => {
                    if !sub.is_zero() {
                        next_polys.push(sub);
                    }
                }
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            let mut rem_vars = all_vars.clone();
            rem_vars.remove(&var);
            match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
                QfFfResult::Sat(mut sub_model) => {
                    let val = rhs.eval(&sub_model);
                    sub_model.insert(var, val);
                    return QfFfResult::Sat(sub_model);
                }
                QfFfResult::Unsat => return QfFfResult::Unsat,
                QfFfResult::Unknown => return QfFfResult::Unknown,
            }
        }
    }

    // 5. Underdetermined / coupled fallback: probe a small set of values for a
    //    variable to find a concrete `Sat` witness (never falsely claims `Unsat`!).
    let Some(pick_var) = basis
        .iter()
        .flat_map(FpPoly::vars)
        .next()
    else {
        return QfFfResult::Unknown;
    };
    let mut rem_vars = all_vars.clone();
    rem_vars.remove(&pick_var);

    let max_probes = 8usize.min(budget.max_nodes);
    let mut tested_all_field = true;
    for probe_i in 0..max_probes {
        let val = BigInt::from(probe_i);
        if &val >= prime {
            break;
        }
        let next_polys: Vec<FpPoly> = basis.iter().map(|g| g.substitute(&pick_var, &val)).collect();
        match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
            QfFfResult::Sat(mut sub_model) => {
                sub_model.insert(pick_var, val);
                return QfFfResult::Sat(sub_model);
            }
            QfFfResult::Unsat => {}
            QfFfResult::Unknown => {
                tested_all_field = false;
            }
        }
    }
    if tested_all_field && BigInt::from(max_probes) >= *prime {
        QfFfResult::Unsat
    } else {
        QfFfResult::Unknown
    }
}

/// Solve a system of polynomial equations `p_i(x_1, ..., x_n) == 0 (mod prime)`.
///
/// Every returned `Sat(model)` is independently verified against all input
/// polynomials before returning.
pub fn solve_qfff(polys: &[FpPoly], prime: &BigInt, budget: SolverBudget) -> QfFfResult {
    if *prime < BigInt::from(2) {
        return QfFfResult::Unknown;
    }
    let mut all_vars = BTreeSet::new();
    for p in polys {
        for v in p.vars() {
            all_vars.insert(v);
        }
    }
    let mut nodes_left = budget.max_nodes.max(1);
    match solve_qfff_inner(polys, &all_vars, prime, budget, &mut nodes_left) {
        QfFfResult::Sat(model) => {
            if verify_qfff_model(polys, &model, prime) {
                QfFfResult::Sat(model)
            } else {
                QfFfResult::Unknown
            }
        }
        other => other,
    }
}

/// Check whether a nonlinear finite-field constraint system has a unique
/// witness for `private_vars` given `public_assign`, or produce two concretely
/// verified distinct witnesses `w1 != w2 (mod prime)`.
///
/// Uses the algebraic Rabinovitch disequality encoding `t * (v - w1[v]) - 1 == 0`
/// over `F_p` for each private variable `v`.
pub fn check_qfff_uniqueness(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> UniquenessResult {
    if *prime < BigInt::from(2) {
        return UniquenessResult::Unknown;
    }

    // 1. Substitute public inputs into the constraint system.
    let reduced_polys: Vec<FpPoly> = polys
        .iter()
        .map(|p| p.substitute_many(public_assign))
        .collect();

    // 2. Find a first witness `w1`.
    let w1_raw = match solve_qfff(&reduced_polys, prime, budget) {
        QfFfResult::Sat(m) => m,
        QfFfResult::Unsat => return UniquenessResult::Unsat,
        QfFfResult::Unknown => return UniquenessResult::Unknown,
    };

    let mut w1: BTreeMap<String, BigInt> = BTreeMap::new();
    for v in private_vars {
        let val = w1_raw
            .get(v)
            .map(|x| mod_norm(x, prime))
            .unwrap_or_else(BigInt::zero);
        w1.insert(v.clone(), val);
    }

    // Verify `w1` together with `public_assign` satisfies all original polynomials.
    let mut full_w1 = public_assign.clone();
    for (k, v) in &w1 {
        full_w1.insert(k.clone(), v.clone());
    }
    if !verify_qfff_model(polys, &full_w1, prime) {
        return UniquenessResult::Unknown;
    }

    // Choose a fresh auxiliary variable name not colliding with any existing variable.
    let mut aux_var = "__qf_ff_neq_inv".to_string();
    let mut existing_vars: BTreeSet<String> = private_vars.iter().cloned().collect();
    for p in polys {
        for v in p.vars() {
            existing_vars.insert(v);
        }
    }
    while existing_vars.contains(&aux_var) {
        aux_var.push('_');
    }

    // 3. For each private variable `v`, test whether `v != w1[v] (mod prime)` is satisfiable
    //    via the exact field encoding `aux_var * (v - w1[v]) - 1 == 0`.
    let mut any_unknown = false;
    for v in private_vars {
        let v_poly = FpPoly::var(v.clone(), prime.clone());
        let w1_val = FpPoly::constant(w1[v].clone(), prime.clone());
        let aux_poly = FpPoly::var(aux_var.clone(), prime.clone());
        let one_poly = FpPoly::constant(BigInt::one(), prime.clone());
        let neq_poly = aux_poly.mul(&v_poly.sub(&w1_val)).sub(&one_poly);

        let mut query = reduced_polys.clone();
        query.push(neq_poly);

        match solve_qfff(&query, prime, budget) {
            QfFfResult::Sat(sol) => {
                let mut w2: BTreeMap<String, BigInt> = BTreeMap::new();
                for pv in private_vars {
                    let val = sol
                        .get(pv)
                        .map(|x| mod_norm(x, prime))
                        .unwrap_or_else(BigInt::zero);
                    w2.insert(pv.clone(), val);
                }
                let mut full_w2 = public_assign.clone();
                for (k, val) in &w2 {
                    full_w2.insert(k.clone(), val.clone());
                }
                let distinct = private_vars
                    .iter()
                    .any(|pv| mod_norm(&w1[pv], prime) != mod_norm(&w2[pv], prime));
                if distinct && verify_qfff_model(polys, &full_w2, prime) {
                    return UniquenessResult::NonUnique {
                        witness1: w1,
                        witness2: w2,
                    };
                }
                any_unknown = true;
            }
            QfFfResult::Unsat => {}
            QfFfResult::Unknown => {
                any_unknown = true;
            }
        }
    }

    if any_unknown {
        UniquenessResult::Unknown
    } else {
        UniquenessResult::Unique(w1)
    }
}
