use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

use super::rat::BigRat;

/// Canonical symbolic multivariate polynomial `sum_i coeff_i * prod_j atom_j^{e_ij}`.
pub(super) type FactorKey = BTreeMap<String, u32>;
pub(super) type SymPoly = BTreeMap<FactorKey, BigRat>;

/// Canonical symbolic rational function `num / den` (`den != 0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SymRat {
    pub(super) num: SymPoly,
    pub(super) den: SymPoly,
}

pub(super) enum SymEval {
    Val(SymRat),
    /// Encountered a denominator that simplifies to exact 0 (e.g. `q_H / (q_H - q_H)`).
    DivByZero,
    /// Unmodeled expression or exceeded symbolic term/bit limits.
    Unknown,
}

const MAX_SYM_TERMS: usize = 256;
const MAX_SYM_LCM_BITS: u64 = 4096;

fn sym_zero() -> SymPoly {
    BTreeMap::new()
}

pub(super) fn sym_one() -> SymPoly {
    sym_const(BigRat::one())
}

fn sym_const(c: BigRat) -> SymPoly {
    let mut m = BTreeMap::new();
    if !c.is_zero() {
        m.insert(BTreeMap::new(), c);
    }
    m
}

fn sym_atom(name: String) -> SymPoly {
    let mut fk = BTreeMap::new();
    fk.insert(name, 1);
    let mut m = BTreeMap::new();
    m.insert(fk, BigRat::one());
    m
}

fn sym_add(lhs: &SymPoly, rhs: &SymPoly) -> Option<SymPoly> {
    let mut out = lhs.clone();
    for (k, v) in rhs {
        let updated = out
            .get(k)
            .map(|existing| existing.add(v))
            .unwrap_or_else(|| v.clone());
        if updated.is_zero() {
            out.remove(k);
        } else {
            out.insert(k.clone(), updated);
        }
        if out.len() > MAX_SYM_TERMS {
            return None;
        }
    }
    Some(out)
}

fn sym_neg(e: &SymPoly) -> SymPoly {
    e.iter().map(|(k, v)| (k.clone(), v.neg())).collect()
}

fn sym_mul(lhs: &SymPoly, rhs: &SymPoly) -> Option<SymPoly> {
    if lhs.is_empty() || rhs.is_empty() {
        return Some(sym_zero());
    }
    if lhs.len().checked_mul(rhs.len())? > MAX_SYM_TERMS * 4 {
        return None;
    }
    let mut out = sym_zero();
    for (kl, vl) in lhs {
        for (kr, vr) in rhs {
            let mut k = kl.clone();
            for (atom, exp) in kr {
                *k.entry(atom.clone()).or_insert(0) += exp;
            }
            let prod = vl.mul(vr);
            if !prod.is_zero() {
                let updated = out
                    .get(&k)
                    .map(|existing| existing.add(&prod))
                    .unwrap_or(prod);
                if updated.is_zero() {
                    out.remove(&k);
                } else {
                    out.insert(k, updated);
                }
            }
            if out.len() > MAX_SYM_TERMS {
                return None;
            }
        }
    }
    Some(out)
}

fn sym_as_const(e: &SymPoly) -> Option<BigRat> {
    if e.is_empty() {
        return Some(BigRat::zero());
    }
    if e.len() == 1 {
        return e.get(&BTreeMap::new()).cloned();
    }
    None
}

fn sym_scale_bigint(p: &SymPoly, factor: &BigRat) -> SymPoly {
    if factor.is_zero() {
        return sym_zero();
    }
    p.iter()
        .filter_map(|(k, v)| {
            let s = v.mul(factor);
            if s.is_zero() {
                None
            } else {
                Some((k.clone(), s))
            }
        })
        .collect()
}

/// Normalize `(num, den)` (`den != 0`):
/// 1. Return `0 / 1` when `num == 0`.
/// 2. Clear rational coefficient denominators via their LCM and divide out common integer content GCD.
/// 3. Cancel common monomial factors shared by every term of both `num` and `den`.
/// 4. Normalize sign so the leading (last in BTreeMap order) term of `den` is positive.
fn sym_rat_normalize(mut num: SymPoly, mut den: SymPoly) -> SymRat {
    if num.is_empty() {
        return SymRat {
            num: sym_zero(),
            den: sym_one(),
        };
    }

    // Clear rational denominators and cancel shared integer content when bounded.
    let mut lcm = BigUint::one();
    let mut can_clear = num.len() + den.len() <= MAX_SYM_TERMS * 2;
    if can_clear {
        for c in num.values().chain(den.values()) {
            let g = lcm.gcd(&c.den);
            let next_bits = lcm.bits() + c.den.bits() - g.bits();
            if next_bits > MAX_SYM_LCM_BITS {
                can_clear = false;
                break;
            }
            lcm = (&lcm / g) * &c.den;
        }
    }
    if can_clear && !lcm.is_zero() {
        let scale = BigRat::from_bigint(BigInt::from(lcm));
        let num_int = sym_scale_bigint(&num, &scale);
        let den_int = sym_scale_bigint(&den, &scale);
        if num_int.values().chain(den_int.values()).all(|c| c.den.is_one()) {
            let mut content = BigUint::zero();
            for c in num_int.values().chain(den_int.values()) {
                let mag = c.num.magnitude();
                content = if content.is_zero() {
                    mag.clone()
                } else {
                    content.gcd(mag)
                };
                if content.is_one() {
                    break;
                }
            }
            if content > BigUint::one() {
                let inv = BigRat::new(BigInt::one(), content).unwrap_or_else(BigRat::one);
                num = sym_scale_bigint(&num_int, &inv);
                den = sym_scale_bigint(&den_int, &inv);
            } else {
                num = num_int;
                den = den_int;
            }
        }
    }

    // Cancel common monomial factors across all terms of both `num` and `den`.
    if let Some((first_key, _)) = num.iter().next() {
        let mut common: BTreeMap<String, u32> = BTreeMap::new();
        for (atom, &exp) in first_key {
            let mut min_exp = exp;
            for fk in num.keys().chain(den.keys()) {
                let e = fk.get(atom).copied().unwrap_or(0);
                min_exp = min_exp.min(e);
                if min_exp == 0 {
                    break;
                }
            }
            if min_exp > 0 {
                common.insert(atom.clone(), min_exp);
            }
        }
        if !common.is_empty() {
            let strip = |poly: SymPoly| -> SymPoly {
                poly.into_iter()
                    .map(|(mut fk, coeff)| {
                        for (atom, &dec) in &common {
                            if let Some(e) = fk.get_mut(atom) {
                                *e -= dec;
                                if *e == 0 {
                                    fk.remove(atom);
                                }
                            }
                        }
                        (fk, coeff)
                    })
                    .collect()
            };
            num = strip(num);
            den = strip(den);
        }
    }

    // Canonicalize sign of `den` so equal ratios share identical `(num, den)`.
    if den
        .iter()
        .next_back()
        .is_some_and(|(_, coeff)| coeff.num.is_negative())
    {
        num = sym_neg(&num);
        den = sym_neg(&den);
    }

    if num == den {
        return SymRat {
            num: sym_one(),
            den: sym_one(),
        };
    }
    SymRat { num, den }
}

impl SymRat {
    pub(super) fn zero() -> Self {
        Self {
            num: sym_zero(),
            den: sym_one(),
        }
    }

    fn from_poly(p: SymPoly) -> Self {
        if p.is_empty() {
            Self::zero()
        } else {
            Self {
                num: p,
                den: sym_one(),
            }
        }
    }

    pub(super) fn from_const(c: BigRat) -> Self {
        Self::from_poly(sym_const(c))
    }

    pub(super) fn from_atom(name: String) -> Self {
        Self::from_poly(sym_atom(name))
    }

    pub(super) fn neg(&self) -> Self {
        Self {
            num: sym_neg(&self.num),
            den: self.den.clone(),
        }
    }

    pub(super) fn add(&self, rhs: &Self) -> Option<Self> {
        if self.num.is_empty() {
            return Some(rhs.clone());
        }
        if rhs.num.is_empty() {
            return Some(self.clone());
        }
        if self.den == rhs.den {
            let num = sym_add(&self.num, &rhs.num)?;
            return Some(sym_rat_normalize(num, self.den.clone()));
        }
        let n1 = sym_mul(&self.num, &rhs.den)?;
        let n2 = sym_mul(&rhs.num, &self.den)?;
        let num = sym_add(&n1, &n2)?;
        if num.is_empty() {
            return Some(Self::zero());
        }
        let den = sym_mul(&self.den, &rhs.den)?;
        Some(sym_rat_normalize(num, den))
    }

    pub(super) fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.num.is_empty() || rhs.num.is_empty() {
            return Some(Self::zero());
        }
        let num = sym_mul(&self.num, &rhs.num)?;
        let den = sym_mul(&self.den, &rhs.den)?;
        Some(sym_rat_normalize(num, den))
    }

    pub(super) fn div(&self, rhs: &Self) -> SymEval {
        if rhs.num.is_empty() {
            return SymEval::DivByZero;
        }
        if self.num.is_empty() {
            return SymEval::Val(Self::zero());
        }
        let (Some(num), Some(den)) = (
            sym_mul(&self.num, &rhs.den),
            sym_mul(&self.den, &rhs.num),
        ) else {
            return SymEval::Unknown;
        };
        SymEval::Val(sym_rat_normalize(num, den))
    }

    pub(super) fn as_const(&self) -> Option<BigRat> {
        if self.num.is_empty() {
            return Some(BigRat::zero());
        }
        let n = sym_as_const(&self.num)?;
        let d = sym_as_const(&self.den)?;
        n.div(&d)
    }
}

