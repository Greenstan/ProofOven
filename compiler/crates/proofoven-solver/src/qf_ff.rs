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
    if an.is_one() {
        return Some(BigInt::one());
    }
    if &an + BigInt::one() == *p {
        return Some(an);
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
                let pwr = if e == 1 {
                    v_val
                } else if e == 2 {
                    mod_mul(&v_val, &v_val, &self.prime)
                } else {
                    v_val.modpow(&BigInt::from(e), &self.prime)
                };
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
                let factor = if e == 1 {
                    vn.clone()
                } else if e == 2 {
                    mod_mul(&vn, &vn, &self.prime)
                } else {
                    vn.modpow(&BigInt::from(e), &self.prime)
                };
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

    /// Single-pass O(nnz(self)) substitution of a map of variable assignments `var -> val (mod p)`.
    pub fn substitute_map(&self, assign: &BTreeMap<String, BigInt>) -> Self {
        if assign.is_empty() || self.terms.is_empty() {
            return self.clone();
        }
        let mut raw = Vec::with_capacity(self.terms.len());
        for (m, c) in &self.terms {
            let mut coeff = c.clone();
            let mut nm = BTreeMap::new();
            let mut zeroed = false;
            for (v, &e) in &m.0 {
                if let Some(val) = assign.get(v) {
                    let vn = mod_norm(val, &self.prime);
                    let factor = if e == 1 {
                        vn
                    } else if e == 2 {
                        mod_mul(&vn, &vn, &self.prime)
                    } else {
                        vn.modpow(&BigInt::from(e), &self.prime)
                    };
                    coeff = mod_mul(&coeff, &factor, &self.prime);
                    if coeff.is_zero() {
                        zeroed = true;
                        break;
                    }
                } else {
                    nm.insert(v.clone(), e);
                }
            }
            if !zeroed && !coeff.is_zero() {
                raw.push((Monomial(nm), coeff));
            }
        }
        Self::from_terms(raw, self.prime.clone())
    }

    /// Substitute multiple variables at once.
    pub fn substitute_many(&self, assign: &BTreeMap<String, BigInt>) -> Self {
        self.substitute_map(assign)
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

// ============================================================================
// Pillar 6.4b: Degree-Stratified Linear-First `AC4` Sparse F_p Gaussian Elimination
// ============================================================================

/// Outcome of the degree-stratified linear-first `AC4` sparse `F_p` Gaussian elimination
/// ZK constraint verifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ac4Result {
    /// Linear contradiction (`0 == c` for `c != 0`) or nonlinear inconsistency over `F_p`.
    OverConstrainedUnsat {
        unsat_row_indices: Vec<usize>,
        proof_summary: String,
    },
    /// Under-constrained circuit with two concretely verified distinct witnesses
    /// (`witness_1 != witness_2` mod `p`) both satisfying 100% of original constraints.
    UnderConstrained {
        free_vars: Vec<String>,
        witness_1: BTreeMap<String, BigInt>,
        witness_2: BTreeMap<String, BigInt>,
    },
    /// Every witness variable is uniquely fixed by the public inputs.
    UniquelyDetermined {
        solved_vars: BTreeMap<String, BigInt>,
        linear_eliminated_count: usize,
        nonlinear_core_size: usize,
    },
    /// Remaining nonlinear core exceeded solver budget after linear-first elimination.
    Unknown {
        reason: String,
        linear_eliminated_count: usize,
        nonlinear_core_size: usize,
    },
}

#[derive(Debug, Clone)]
struct SparseLinRow {
    /// Non-zero coefficients `col_id -> coeff in [1, p)`.
    coeffs: BTreeMap<usize, BigInt>,
    /// Right-hand side in `[0, p)` representing `sum(coeffs[c] * x_c) == rhs (mod p)`.
    rhs: BigInt,
    /// Provenance node ID for O(1) dependency tracking during Gaussian elimination.
    prov_id: usize,
}

#[derive(Debug, Default)]
struct ProvenanceGraph {
    orig_row: Vec<Option<usize>>,
    parents: Vec<Vec<usize>>,
}

impl ProvenanceGraph {
    fn new_leaf(&mut self, orig_idx: usize) -> usize {
        let id = self.orig_row.len();
        self.orig_row.push(Some(orig_idx));
        self.parents.push(Vec::new());
        id
    }

    fn link(&mut self, target_prov: usize, pivot_prov: usize) {
        self.parents[target_prov].push(pivot_prov);
    }

    fn collect_orig_rows(&self, root_prov: usize) -> Vec<usize> {
        let mut visited = BTreeSet::new();
        let mut origs = BTreeSet::new();
        let mut stack = vec![root_prov];
        while let Some(u) = stack.pop() {
            if !visited.insert(u) {
                continue;
            }
            if let Some(o) = self.orig_row[u] {
                origs.insert(o);
            }
            for &p in &self.parents[u] {
                if !visited.contains(&p) {
                    stack.push(p);
                }
            }
        }
        origs.into_iter().collect()
    }
}

fn poly_to_sparse_linear(
    poly: &FpPoly,
    var_to_col: &BTreeMap<String, usize>,
    prov_id: usize,
    prime: &BigInt,
) -> Option<SparseLinRow> {
    let mut coeffs = BTreeMap::new();
    let mut const_term = BigInt::zero();
    for (m, c) in &poly.terms {
        let deg = m.total_degree();
        if deg == 0 {
            const_term = mod_add(&const_term, c, prime);
        } else if deg == 1 {
            let (var_name, _) = m.0.iter().next()?;
            let &col = var_to_col.get(var_name)?;
            let updated = match coeffs.get(&col) {
                Some(prev) => mod_add(prev, c, prime),
                None => mod_norm(c, prime),
            };
            if updated.is_zero() {
                coeffs.remove(&col);
            } else {
                coeffs.insert(col, updated);
            }
        } else {
            return None;
        }
    }
    let rhs = mod_neg(&const_term, prime);
    Some(SparseLinRow {
        coeffs,
        rhs,
        prov_id,
    })
}

fn sparse_pivot_to_rhs_poly(
    pcol: usize,
    row: &SparseLinRow,
    col_to_var: &[String],
    prime: &BigInt,
) -> FpPoly {
    let mut raw = Vec::with_capacity(row.coeffs.len());
    if !row.rhs.is_zero() {
        raw.push((Monomial::one(), row.rhs.clone()));
    }
    for (&c, coeff) in &row.coeffs {
        if c != pcol {
            raw.push((Monomial::var(col_to_var[c].clone()), mod_neg(coeff, prime)));
        }
    }
    FpPoly::from_terms(raw, prime.clone())
}

fn sparse_row_to_poly(row: &SparseLinRow, col_to_var: &[String], prime: &BigInt) -> FpPoly {
    let mut raw = Vec::with_capacity(row.coeffs.len() + 1);
    for (&c, coeff) in &row.coeffs {
        raw.push((Monomial::var(col_to_var[c].clone()), coeff.clone()));
    }
    if !row.rhs.is_zero() {
        raw.push((Monomial::one(), mod_neg(&row.rhs, prime)));
    }
    FpPoly::from_terms(raw, prime.clone())
}

/// Evaluate all RREF parametric pivot rows and fixed variables to lift a partial assignment
/// (covering free / nonlinear-core variables) to a complete witness map over all witness vars.
fn lift_witness(
    base_assign: &BTreeMap<String, BigInt>,
    fixed_vars: &BTreeMap<String, BigInt>,
    parametric_pivots: &[(usize, SparseLinRow)],
    col_to_var: &[String],
    all_witness_vars: &BTreeSet<String>,
    prime: &BigInt,
) -> BTreeMap<String, BigInt> {
    let mut out = BTreeMap::new();
    for v in all_witness_vars {
        if let Some(val) = fixed_vars.get(v) {
            out.insert(v.clone(), mod_norm(val, prime));
        } else if let Some(val) = base_assign.get(v) {
            out.insert(v.clone(), mod_norm(val, prime));
        } else {
            out.insert(v.clone(), BigInt::zero());
        }
    }
    // Evaluate every RREF pivot variable from the free variables.
    for (pcol, row) in parametric_pivots {
        let mut acc = row.rhs.clone();
        for (&c, coeff) in &row.coeffs {
            if c == *pcol {
                continue;
            }
            let v_val = out
                .get(&col_to_var[c])
                .cloned()
                .unwrap_or_else(BigInt::zero);
            if !v_val.is_zero() {
                let prod = mod_mul(coeff, &v_val, prime);
                acc = mod_sub(&acc, &prod, prime);
            }
        }
        out.insert(col_to_var[*pcol].clone(), acc);
    }
    out
}

fn verify_full_witness(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    witness: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    let mut full = BTreeMap::new();
    for (k, v) in witness {
        full.insert(k.clone(), mod_norm(v, prime));
    }
    for (k, v) in public_assign {
        full.insert(k.clone(), mod_norm(v, prime));
    }
    polys.iter().all(|p| p.eval(&full).is_zero())
}

/// Sparse Gauss-Jordan RREF over `F_p` using minimum-nnz row selection and Markowitz /
/// nonlinear-decoupling column selection (`(nl_freq, col_degree, col_id)`).
fn sparse_rref_fp(
    linear_rows: Vec<SparseLinRow>,
    num_cols: usize,
    nl_var_freq: &[usize],
    prov: &mut ProvenanceGraph,
    prime: &BigInt,
) -> Result<(Vec<(usize, BigInt)>, Vec<(usize, SparseLinRow)>), Ac4Result> {
    let mut rows: Vec<Option<SparseLinRow>> = linear_rows.into_iter().map(Some).collect();
    let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_cols];
    let mut unpivoted: BTreeSet<usize> = BTreeSet::new();
    let mut row_queue: BTreeSet<(usize, usize)> = BTreeSet::new();

    for (rid, opt_r) in rows.iter().enumerate() {
        if let Some(r) = opt_r {
            for &c in r.coeffs.keys() {
                col_rows[c].insert(rid);
            }
            unpivoted.insert(rid);
            row_queue.insert((r.coeffs.len(), rid));
        }
    }

    let mut pivots: Vec<(usize, usize)> = Vec::new();

    while let Some((_nnz, rid)) = row_queue.pop_first() {
        if !unpivoted.remove(&rid) {
            continue;
        }
        let Some(row_ref) = rows[rid].as_ref() else {
            continue;
        };
        if row_ref.coeffs.is_empty() {
            if !row_ref.rhs.is_zero() {
                let unsat_row_indices = prov.collect_orig_rows(row_ref.prov_id);
                return Err(Ac4Result::OverConstrainedUnsat {
                    unsat_row_indices,
                    proof_summary: format!(
                        "sparse F_p Gaussian elimination derived linear contradiction 0 == {} (mod p)",
                        row_ref.rhs
                    ),
                });
            }
            rows[rid] = None;
            continue;
        }

        // Choose pivot column minimizing (nonlinear_frequency, column_fill_degree, col_id).
        let pcol = *row_ref
            .coeffs
            .keys()
            .min_by_key(|&&c| (nl_var_freq[c], col_rows[c].len(), c))
            .expect("non-empty row");

        // Scale pivot row so `coeffs[pcol] == 1`.
        let lead = row_ref.coeffs[&pcol].clone();
        if !lead.is_one() {
            let Some(inv) = mod_inv(&lead, prime) else {
                return Err(Ac4Result::Unknown {
                    reason: format!("non-invertible pivot coefficient {lead} mod {prime}"),
                    linear_eliminated_count: 0,
                    nonlinear_core_size: 0,
                });
            };
            let r_mut = rows[rid].as_mut().expect("pivot row present");
            for val in r_mut.coeffs.values_mut() {
                *val = mod_mul(val, &inv, prime);
            }
            r_mut.rhs = mod_mul(&r_mut.rhs, &inv, prime);
        }

        let (pivot_non_pivot, pivot_rhs, pivot_prov_id) = {
            let pr = rows[rid].as_ref().expect("pivot row present");
            let non_piv: Vec<(usize, BigInt)> = pr
                .coeffs
                .iter()
                .filter(|&(&c, _)| c != pcol)
                .map(|(&c, v)| (c, v.clone()))
                .collect();
            (non_piv, pr.rhs.clone(), pr.prov_id)
        };

        // Eliminate `pcol` from ALL other active rows (Gauss-Jordan single-pass RREF).
        let targets: Vec<usize> = col_rows[pcol]
            .iter()
            .copied()
            .filter(|&other| other != rid)
            .collect();

        for other in targets {
            col_rows[pcol].remove(&other);
            let is_unpiv = unpivoted.contains(&other);
            let Some(other_row) = rows[other].as_mut() else {
                continue;
            };
            let old_nnz = other_row.coeffs.len();
            if is_unpiv {
                row_queue.remove(&(old_nnz, other));
            }
            let Some(factor) = other_row.coeffs.remove(&pcol) else {
                if is_unpiv {
                    row_queue.insert((other_row.coeffs.len(), other));
                }
                continue;
            };

            for (c, pv) in &pivot_non_pivot {
                let sub_val = mod_mul(&factor, pv, prime);
                let new_val = match other_row.coeffs.get(c) {
                    Some(cur) => mod_sub(cur, &sub_val, prime),
                    None => mod_neg(&sub_val, prime),
                };
                if new_val.is_zero() {
                    other_row.coeffs.remove(c);
                    col_rows[*c].remove(&other);
                } else {
                    other_row.coeffs.insert(*c, new_val);
                    col_rows[*c].insert(other);
                }
            }

            if !pivot_rhs.is_zero() {
                let rhs_sub = mod_mul(&factor, &pivot_rhs, prime);
                other_row.rhs = mod_sub(&other_row.rhs, &rhs_sub, prime);
            }
            prov.link(other_row.prov_id, pivot_prov_id);

            if is_unpiv {
                if other_row.coeffs.is_empty() {
                    if !other_row.rhs.is_zero() {
                        let unsat_row_indices = prov.collect_orig_rows(other_row.prov_id);
                        return Err(Ac4Result::OverConstrainedUnsat {
                            unsat_row_indices,
                            proof_summary: format!(
                                "sparse F_p Gaussian elimination derived linear contradiction 0 == {} (mod p)",
                                other_row.rhs
                            ),
                        });
                    }
                    unpivoted.remove(&other);
                    rows[other] = None;
                } else {
                    row_queue.insert((other_row.coeffs.len(), other));
                }
            }
        }

        pivots.push((pcol, rid));
    }

    let mut solved_consts: Vec<(usize, BigInt)> = Vec::new();
    let mut parametric_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    for (pcol, rid) in pivots {
        let Some(row) = rows[rid].take() else {
            continue;
        };
        if row.coeffs.len() == 1 {
            solved_consts.push((pcol, row.rhs));
        } else {
            parametric_pivots.push((pcol, row));
        }
    }

    Ok((solved_consts, parametric_pivots))
}

/// Degree-stratified linear-first `AC4` sparse `F_p` Gaussian elimination verifier for
/// R1CS / polynomial ZK constraint systems over arbitrary prime fields `F_p` (including
/// 254-bit BN254 and 255-bit BLS12-381 scalar primes).
///
/// Pipeline:
/// 1. Substitute `public_assign` into all constraints in single-pass O(nnz).
/// 2. Partition remaining constraints into linear (`deg <= 1`) vs. nonlinear (`deg >= 2`).
/// 3. Run sparse Gauss-Jordan RREF in `F_p` to eliminate uniquely determined linear variables
///    and small-support affine dependencies, substitute into the nonlinear core, and iterate
///    to fixpoint.
/// 4. Certify one of `OverConstrainedUnsat`, `UnderConstrained` (with two concretely verified
///    distinct witnesses `witness_1 != witness_2`), or `UniquelyDetermined`.
pub fn solve_ac4_linear_first(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> Ac4Result {
    if *prime < BigInt::from(2) {
        return Ac4Result::Unknown {
            reason: format!("modulus {prime} must be a prime >= 2"),
            linear_eliminated_count: 0,
            nonlinear_core_size: polys.len(),
        };
    }

    let norm_public: BTreeMap<String, BigInt> = public_assign
        .iter()
        .map(|(k, v)| (k.clone(), mod_norm(v, prime)))
        .collect();

    // Collect all witness variables deterministically.
    let mut all_witness_vars: BTreeSet<String> = private_vars.iter().cloned().collect();
    for p in polys {
        for v in p.vars() {
            if !norm_public.contains_key(&v) {
                all_witness_vars.insert(v);
            }
        }
    }

    let col_to_var: Vec<String> = all_witness_vars.iter().cloned().collect();
    let var_to_col: BTreeMap<String, usize> = col_to_var
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), i))
        .collect();
    let num_cols = col_to_var.len();

    let mut prov = ProvenanceGraph::default();
    let mut linear_rows: Vec<SparseLinRow> = Vec::new();
    let mut nonlinear_core: Vec<(usize, FpPoly)> = Vec::new();

    // Step 1: Substitute public inputs and partition linear (`deg <= 1`) vs. nonlinear (`deg >= 2`).
    for (idx, poly) in polys.iter().enumerate() {
        let sub = poly.substitute_map(&norm_public);
        if sub.is_zero() {
            continue;
        }
        if sub.is_nonzero_constant() {
            return Ac4Result::OverConstrainedUnsat {
                unsat_row_indices: vec![idx],
                proof_summary: format!(
                    "constraint row {idx} reduces to non-zero constant under public inputs"
                ),
            };
        }
        if sub.total_degree() <= 1 {
            let pid = prov.new_leaf(idx);
            if let Some(row) = poly_to_sparse_linear(&sub, &var_to_col, pid, prime) {
                linear_rows.push(row);
            }
        } else {
            nonlinear_core.push((idx, sub));
        }
    }

    // Step 2: Iterative linear-first fixpoint loop.
    let mut fixed_vars: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut parametric_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    let mut linear_eliminated_count = 0usize;

    loop {
        // Compute variable frequency in current nonlinear core so RREF prioritizes decoupling
        // purely linear variables from the nonlinear core.
        let mut nl_var_freq = vec![0usize; num_cols];
        for (_, p) in &nonlinear_core {
            for v in p.vars() {
                if let Some(&c) = var_to_col.get(&v) {
                    nl_var_freq[c] += 1;
                }
            }
        }

        // Combine any carried parametric pivots with newly linearized rows.
        let mut combined_linear = Vec::with_capacity(parametric_pivots.len() + linear_rows.len());
        for (_, row) in parametric_pivots.drain(..) {
            combined_linear.push(row);
        }
        combined_linear.append(&mut linear_rows);

        let (solved_consts, new_parametric) =
            match sparse_rref_fp(combined_linear, num_cols, &nl_var_freq, &mut prov, prime) {
                Ok(res) => res,
                Err(early) => return early,
            };
        parametric_pivots = new_parametric;

        let mut newly_solved: BTreeMap<String, BigInt> = BTreeMap::new();
        for (col, val) in solved_consts {
            let name = col_to_var[col].clone();
            if let Some(prev) = fixed_vars.get(&name) {
                if *prev != val {
                    return Ac4Result::OverConstrainedUnsat {
                        unsat_row_indices: Vec::new(),
                        proof_summary: format!(
                            "variable '{name}' over-constrained to conflicting values {prev} vs {val} mod p"
                        ),
                    };
                }
            } else {
                fixed_vars.insert(name.clone(), val.clone());
                newly_solved.insert(name, val);
                linear_eliminated_count += 1;
            }
        }

        let mut made_progress = false;

        // Substitute newly solved linear constants into the nonlinear core (only touching
        // polynomials whose variables intersect `newly_solved`).
        if !newly_solved.is_empty() && !nonlinear_core.is_empty() {
            let mut next_nl = Vec::with_capacity(nonlinear_core.len());
            for (orig_idx, poly) in nonlinear_core.drain(..) {
                let touches = poly
                    .terms
                    .keys()
                    .any(|m| m.0.keys().any(|v| newly_solved.contains_key(v)));
                let updated = if touches {
                    poly.substitute_map(&newly_solved)
                } else {
                    poly
                };
                if updated.is_zero() {
                    made_progress = true;
                    continue;
                }
                if updated.is_nonzero_constant() {
                    return Ac4Result::OverConstrainedUnsat {
                        unsat_row_indices: vec![orig_idx],
                        proof_summary: format!(
                            "nonlinear constraint row {orig_idx} became non-zero constant after linear elimination"
                        ),
                    };
                }
                if updated.total_degree() <= 1 {
                    let pid = prov.new_leaf(orig_idx);
                    if let Some(row) = poly_to_sparse_linear(&updated, &var_to_col, pid, prime) {
                        linear_rows.push(row);
                        made_progress = true;
                    }
                } else {
                    next_nl.push((orig_idx, updated));
                }
            }
            nonlinear_core = next_nl;
        }

        // If no new constants emerged, try small-support affine substitution (`x_p = rhs - sum c_f * x_f`
        // with <= 2 free variables) for any pivot variable appearing in `nonlinear_core`.
        if !made_progress && !nonlinear_core.is_empty() && !parametric_pivots.is_empty() {
            let mut nl_vars = BTreeSet::new();
            for (_, p) in &nonlinear_core {
                for v in p.vars() {
                    nl_vars.insert(v);
                }
            }
            let sub_candidate = parametric_pivots
                .iter()
                .find(|(pcol, row)| row.coeffs.len() <= 3 && nl_vars.contains(&col_to_var[*pcol]))
                .map(|(pcol, row)| {
                    (
                        col_to_var[*pcol].clone(),
                        sparse_pivot_to_rhs_poly(*pcol, row, &col_to_var, prime),
                    )
                });

            if let Some((pvar, rhs_poly)) = sub_candidate {
                let mut next_nl = Vec::with_capacity(nonlinear_core.len());
                let mut all_ok = true;
                let mut temp_lin = Vec::new();
                for (orig_idx, poly) in &nonlinear_core {
                    let touches = poly.terms.keys().any(|m| m.0.contains_key(&pvar));
                    if !touches {
                        next_nl.push((*orig_idx, poly.clone()));
                        continue;
                    }
                    let Some(updated) = substitute_poly(poly, &pvar, &rhs_poly, budget.max_degree)
                    else {
                        all_ok = false;
                        break;
                    };
                    if updated.is_zero() {
                        continue;
                    }
                    if updated.is_nonzero_constant() {
                        return Ac4Result::OverConstrainedUnsat {
                            unsat_row_indices: vec![*orig_idx],
                            proof_summary: format!(
                                "nonlinear constraint row {orig_idx} became non-zero constant after affine pivot substitution"
                            ),
                        };
                    }
                    if updated.total_degree() <= 1 {
                        let pid = prov.new_leaf(*orig_idx);
                        if let Some(row) = poly_to_sparse_linear(&updated, &var_to_col, pid, prime)
                        {
                            temp_lin.push(row);
                        }
                    } else {
                        next_nl.push((*orig_idx, updated));
                    }
                }
                if all_ok {
                    nonlinear_core = next_nl;
                    linear_rows.extend(temp_lin);
                    made_progress = true;
                }
            }
        }

        if !made_progress {
            break;
        }
    }

    // Step 3: Classify and certify residual system after linear-first fixpoint.
    let pivot_cols: BTreeSet<usize> = parametric_pivots.iter().map(|(c, _)| *c).collect();

    if nonlinear_core.is_empty() {
        // Purely linear residual system in RREF.
        let free_vars: Vec<String> = col_to_var
            .iter()
            .enumerate()
            .filter(|(c, name)| !fixed_vars.contains_key(*name) && !pivot_cols.contains(c))
            .map(|(_, name)| name.clone())
            .collect();

        if free_vars.is_empty() {
            let solved_vars = lift_witness(
                &BTreeMap::new(),
                &fixed_vars,
                &parametric_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            if verify_full_witness(polys, &norm_public, &solved_vars, prime) {
                return Ac4Result::UniquelyDetermined {
                    solved_vars,
                    linear_eliminated_count,
                    nonlinear_core_size: 0,
                };
            }
            return Ac4Result::Unknown {
                reason: "internal verification mismatch on linear solution".to_string(),
                linear_eliminated_count,
                nonlinear_core_size: 0,
            };
        }

        // Synthesize two distinct concrete witnesses in O(N) by setting `free_vars[0] = 0` vs `1`.
        let base_1: BTreeMap<String, BigInt> = BTreeMap::new();
        let mut base_2: BTreeMap<String, BigInt> = BTreeMap::new();
        base_2.insert(free_vars[0].clone(), BigInt::one());

        let witness_1 = lift_witness(
            &base_1,
            &fixed_vars,
            &parametric_pivots,
            &col_to_var,
            &all_witness_vars,
            prime,
        );
        let witness_2 = lift_witness(
            &base_2,
            &fixed_vars,
            &parametric_pivots,
            &col_to_var,
            &all_witness_vars,
            prime,
        );

        if witness_1 != witness_2
            && verify_full_witness(polys, &norm_public, &witness_1, prime)
            && verify_full_witness(polys, &norm_public, &witness_2, prime)
        {
            return Ac4Result::UnderConstrained {
                free_vars,
                witness_1,
                witness_2,
            };
        }

        return Ac4Result::Unknown {
            reason: "failed to verify synthesized linear witnesses".to_string(),
            linear_eliminated_count,
            nonlinear_core_size: 0,
        };
    }

    // Nonlinear core is non-empty: include any remaining parametric pivot row whose pivot
    // variable still appears inside `nonlinear_core` so coupled constraints are preserved.
    let nonlinear_core_size = nonlinear_core.len();
    let mut core_polys: Vec<FpPoly> = nonlinear_core.iter().map(|(_, p)| p.clone()).collect();
    let mut core_vars: BTreeSet<String> = BTreeSet::new();
    for p in &core_polys {
        for v in p.vars() {
            core_vars.insert(v);
        }
    }
    let mut decoupled_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    for (pcol, row) in parametric_pivots {
        if core_vars.contains(&col_to_var[pcol]) {
            let lin_poly = sparse_row_to_poly(&row, &col_to_var, prime);
            for v in lin_poly.vars() {
                core_vars.insert(v);
            }
            core_polys.push(lin_poly);
        } else {
            decoupled_pivots.push((pcol, row));
        }
    }
    let decoupled_pivot_cols: BTreeSet<usize> =
        decoupled_pivots.iter().map(|(c, _)| *c).collect();

    let core_vars_vec: Vec<String> = core_vars.iter().cloned().collect();
    let unconstrained_free_vars: Vec<String> = col_to_var
        .iter()
        .enumerate()
        .filter(|(c, name)| {
            !fixed_vars.contains_key(*name)
                && !core_vars.contains(*name)
                && !decoupled_pivot_cols.contains(c)
        })
        .map(|(_, name)| name.clone())
        .collect();

    match check_qfff_uniqueness(&core_polys, &BTreeMap::new(), &core_vars_vec, prime, budget) {
        UniquenessResult::Unsat => Ac4Result::OverConstrainedUnsat {
            unsat_row_indices: nonlinear_core.iter().map(|(idx, _)| *idx).collect(),
            proof_summary:
                "nonlinear core after sparse F_p Gaussian elimination is unsatisfiable over F_p"
                    .to_string(),
        },
        UniquenessResult::NonUnique { witness1, witness2 } => {
            let full_w1 = lift_witness(
                &witness1,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            let full_w2 = lift_witness(
                &witness2,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            let mut free_set: BTreeSet<String> = unconstrained_free_vars.into_iter().collect();
            for v in &all_witness_vars {
                if full_w1.get(v) != full_w2.get(v) {
                    free_set.insert(v.clone());
                }
            }
            if full_w1 != full_w2
                && verify_full_witness(polys, &norm_public, &full_w1, prime)
                && verify_full_witness(polys, &norm_public, &full_w2, prime)
            {
                Ac4Result::UnderConstrained {
                    free_vars: free_set.into_iter().collect(),
                    witness_1: full_w1,
                    witness_2: full_w2,
                }
            } else {
                Ac4Result::Unknown {
                    reason: "nonlinear witnesses failed full-circuit verification".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            }
        }
        UniquenessResult::Unique(core_sol) => {
            if !unconstrained_free_vars.is_empty() {
                let mut b1 = core_sol.clone();
                b1.insert(unconstrained_free_vars[0].clone(), BigInt::zero());
                let mut b2 = core_sol;
                b2.insert(unconstrained_free_vars[0].clone(), BigInt::one());

                let full_w1 = lift_witness(
                    &b1,
                    &fixed_vars,
                    &decoupled_pivots,
                    &col_to_var,
                    &all_witness_vars,
                    prime,
                );
                let full_w2 = lift_witness(
                    &b2,
                    &fixed_vars,
                    &decoupled_pivots,
                    &col_to_var,
                    &all_witness_vars,
                    prime,
                );
                if full_w1 != full_w2
                    && verify_full_witness(polys, &norm_public, &full_w1, prime)
                    && verify_full_witness(polys, &norm_public, &full_w2, prime)
                {
                    return Ac4Result::UnderConstrained {
                        free_vars: unconstrained_free_vars,
                        witness_1: full_w1,
                        witness_2: full_w2,
                    };
                }
                return Ac4Result::Unknown {
                    reason: "failed to verify unconstrained-variable witness pair".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                };
            }

            let solved_vars = lift_witness(
                &core_sol,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            if verify_full_witness(polys, &norm_public, &solved_vars, prime) {
                Ac4Result::UniquelyDetermined {
                    solved_vars,
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            } else {
                Ac4Result::Unknown {
                    reason: "solved core assignment failed full-circuit verification".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            }
        }
        UniquenessResult::Unknown => Ac4Result::Unknown {
            reason: "nonlinear core exceeded QF_FF Gröbner/root-finding budget".to_string(),
            linear_eliminated_count,
            nonlinear_core_size,
        },
    }
}
