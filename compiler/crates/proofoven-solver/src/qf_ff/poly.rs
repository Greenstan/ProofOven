use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::field::{mod_add, mod_inv, mod_mul, mod_neg, mod_norm, mod_sub};
use super::monomial::Monomial;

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
