use num_bigint::{BigInt, BigUint};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_ir::{BurnCause, OvenVerdict, TypedIr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::proto_falsify::format_expr_compact;
use crate::witness::{make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness};

/// Exact signed rational `num / den` (`den > 0`) in lowest terms, arbitrary precision.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BigRat {
    num: BigInt,
    den: BigUint,
}

impl BigRat {
    fn new(num: BigInt, den: BigUint) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if num.is_zero() {
            return Some(Self::zero());
        }
        let g = num.magnitude().gcd(&den);
        if g.is_one() {
            Some(Self { num, den })
        } else {
            let g_int = BigInt::from(g.clone());
            Some(Self {
                num: num / g_int,
                den: den / g,
            })
        }
    }

    fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigUint::one(),
        }
    }

    fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigUint::one(),
        }
    }

    fn from_u64_pair(num: u64, den: u64) -> Option<Self> {
        Self::new(BigInt::from(num), BigUint::from(den))
    }

    fn from_bigint(num: BigInt) -> Self {
        Self {
            num,
            den: BigUint::one(),
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_pos(&self) -> bool {
        self.num.is_positive()
    }

    fn neg(&self) -> Self {
        Self {
            num: -self.num.clone(),
            den: self.den.clone(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let g = self.den.gcd(&other.den);
        let d1 = &self.den / &g;
        let d2 = &other.den / &g;
        let num = &self.num * BigInt::from(d2.clone()) + &other.num * BigInt::from(d1);
        let den = &self.den * d2;
        Self::new(num, den).unwrap_or_else(Self::zero)
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let num = &self.num * &other.num;
        let den = &self.den * &other.den;
        Self::new(num, den).unwrap_or_else(Self::zero)
    }

    fn div(&self, other: &Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let mut num = &self.num * BigInt::from(other.den.clone());
        let den = &self.den * other.num.magnitude();
        if other.num.is_negative() {
            num = -num;
        }
        Self::new(num, den)
    }

    fn abs_diff(&self, other: &Self) -> Self {
        let d = self.sub(other);
        Self {
            num: d.num.abs(),
            den: d.den,
        }
    }

    fn div_two(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self::new(self.num.clone(), &self.den * 2u32).unwrap_or_else(Self::zero)
        }
    }

    fn gt(&self, other: &Self) -> bool {
        let lhs = &self.num * BigInt::from(other.den.clone());
        let rhs = &other.num * BigInt::from(self.den.clone());
        lhs > rhs
    }

    fn cmp_rat(&self, other: &Self) -> std::cmp::Ordering {
        let lhs = &self.num * BigInt::from(other.den.clone());
        let rhs = &other.num * BigInt::from(self.den.clone());
        lhs.cmp(&rhs)
    }

    fn pow_u32(&self, exp: u32) -> Option<Self> {
        const MAX_POW_BITS: u64 = 4096;
        if exp == 0 {
            return Some(Self::one());
        }
        if self.is_zero() {
            return Some(Self::zero());
        }
        let num_bits = self.num.bits().saturating_mul(exp as u64);
        let den_bits = self.den.bits().saturating_mul(exp as u64);
        if num_bits > MAX_POW_BITS || den_bits > MAX_POW_BITS {
            return None;
        }
        Self::new(self.num.pow(exp), self.den.pow(exp))
    }

    fn as_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        // Shift numerator/denominator safely when magnitudes exceed f64::MAX (~2^1024).
        let nb = self.num.bits();
        let db = self.den.bits();
        if nb < 1000 && db < 1000 {
            if let (Some(n), Some(d)) = (self.num.to_f64(), self.den.to_f64()) {
                return n / d;
            }
        }
        let diff = nb as i64 - db as i64;
        if diff > 1020 {
            return if self.num.is_negative() {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
        }
        if diff < -1070 {
            return 0.0;
        }
        let shift_n = nb.saturating_sub(64);
        let shift_d = db.saturating_sub(64);
        let n_hi = (self.num.magnitude() >> shift_n).to_f64().unwrap_or(0.0);
        let d_hi = (&self.den >> shift_d).to_f64().unwrap_or(1.0);
        let mag = (n_hi / d_hi) * 2f64.powi((shift_n as i32) - (shift_d as i32));
        if self.num.is_negative() { -mag } else { mag }
    }

    fn fmt_exact(&self) -> String {
        if self.den.is_one() {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }

    fn is_quarter(&self) -> bool {
        self.num == BigInt::from(1u32) && self.den == BigUint::from(4u32)
    }
}

/// Parse a finite `f64` from its exact shortest decimal representation (zero `1e-6` rounding).
fn parse_decimal_rat(f: f64) -> Option<BigRat> {
    if !f.is_finite() {
        return None;
    }
    if f == 0.0 {
        return Some(BigRat::zero());
    }
    let s = format!("{f}");
    let (neg, rest) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.as_str()),
    };
    let (mantissa, exp10) = match rest.find(['e', 'E']) {
        Some(i) => (
            &rest[..i],
            rest[i + 1..].parse::<i32>().ok()?,
        ),
        None => (rest, 0i32),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((a, b)) => (a, b),
        None => (mantissa, ""),
    };
    let digits = format!("{int_part}{frac_part}");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let scale = exp10.checked_sub(i32::try_from(frac_part.len()).ok()?)?;
    if scale.abs() > 4096 {
        return None;
    }
    let mut num = BigInt::parse_bytes(digits.as_bytes(), 10)?;
    if neg {
        num = -num;
    }
    let ten = BigUint::from(10u32);
    if scale >= 0 {
        let factor = ten.pow(scale as u32);
        BigRat::new(num * BigInt::from(factor), BigUint::one())
    } else {
        let den = ten.pow((-scale) as u32);
        BigRat::new(num, den)
    }
}

fn parse_bigint_literal(raw: &str) -> Option<BigInt> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    let (neg, rest) = match cleaned.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, cleaned.as_str()),
    };
    let val = if let Some(h) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
        BigInt::parse_bytes(h.as_bytes(), 16)?
    } else if let Some(b) = rest.strip_prefix("0b").or_else(|| rest.strip_prefix("0B")) {
        BigInt::parse_bytes(b.as_bytes(), 2)?
    } else {
        BigInt::parse_bytes(rest.as_bytes(), 10)?
    };
    Some(if neg { -val } else { val })
}

/// Compute exact Total Variation Distance $\mathrm{TVD}(P, Q) = \frac{1}{2} \sum_i |p_i - q_i|$
/// using exact arbitrary-precision rational arithmetic with zero floating-point rounding error.
pub fn exact_tvd(dist_real: &[(u64, u64)], dist_ideal: &[(u64, u64)]) -> Option<(u128, u128)> {
    let len = dist_real.len().max(dist_ideal.len());
    let mut sum = BigRat::zero();
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let p = BigRat::from_u64_pair(pn, pd)?;
        let q = BigRat::from_u64_pair(qn, qd)?;
        sum = sum.add(&p.abs_diff(&q));
    }
    let tvd = sum.div_two();
    let num = tvd.num.to_u128()?;
    let den = tvd.den.to_u128()?;
    Some((num, den))
}

/// Evaluate a finite-domain reduction bound claim against exact real and ideal distributions.
///
/// Computes exact rational TVD = `(1/2) * sum |p_i - q_i|` and independently verifies the
/// optimal distinguishing event `T = { i : p_i > q_i }` achieves `Pr[T | Real] - Pr[T | Ideal] == TVD`.
/// Returns a verified `AttackWitness` (`E_REDUCTION_FALSIFIED`) iff `TVD > claimed_num / claimed_den`.
pub fn falsify_finite_bound(
    claimed_num: u64,
    claimed_den: u64,
    dist_real: &[(u64, u64)],
    dist_ideal: &[(u64, u64)],
) -> Option<AttackWitness> {
    let claimed = BigRat::from_u64_pair(claimed_num, claimed_den)?;
    let len = dist_real.len().max(dist_ideal.len());
    let mut real_rats = Vec::with_capacity(len);
    let mut ideal_rats = Vec::with_capacity(len);
    for i in 0..len {
        let (pn, pd) = dist_real.get(i).copied().unwrap_or((0, 1));
        let (qn, qd) = dist_ideal.get(i).copied().unwrap_or((0, 1));
        let label = format!("{i}");
        real_rats.push((label.clone(), label.clone(), BigRat::from_u64_pair(pn, pd)?));
        ideal_rats.push((label.clone(), label, BigRat::from_u64_pair(qn, qd)?));
    }
    falsify_finite_dist_named(
        "RED-FINITE-TVD",
        "finite_domain_reduction",
        Span::default(),
        &claimed,
        &real_rats,
        &ideal_rats,
    )
}

fn falsify_finite_dist_named(
    attack_id: &str,
    target_name: &str,
    span: Span,
    claimed: &BigRat,
    dist_real: &[(String, String, BigRat)],
    dist_ideal: &[(String, String, BigRat)],
) -> Option<AttackWitness> {
    let mut map_r: BTreeMap<&str, BigRat> = BTreeMap::new();
    let mut map_i: BTreeMap<&str, BigRat> = BTreeMap::new();
    let mut labels: BTreeMap<&str, &str> = BTreeMap::new();
    for (k, lbl, v) in dist_real {
        let entry = map_r.entry(k.as_str()).or_insert_with(BigRat::zero);
        *entry = entry.add(v);
        labels.entry(k.as_str()).or_insert(lbl.as_str());
    }
    for (k, lbl, v) in dist_ideal {
        let entry = map_i.entry(k.as_str()).or_insert_with(BigRat::zero);
        *entry = entry.add(v);
        labels.entry(k.as_str()).or_insert(lbl.as_str());
    }
    let mut keys: Vec<&str> = map_r.keys().chain(map_i.keys()).copied().collect();
    keys.sort_unstable();
    keys.dedup();

    let mut sum = BigRat::zero();
    for k in &keys {
        let p = map_r.get(k).cloned().unwrap_or_else(BigRat::zero);
        let q = map_i.get(k).cloned().unwrap_or_else(BigRat::zero);
        sum = sum.add(&p.abs_diff(&q));
    }
    let tvd = sum.div_two();
    if !tvd.gt(claimed) {
        return None;
    }

    // Independent re-execution: evaluate optimal distinguisher event T = { y : p(y) > q(y) }.
    let mut pr_real_t = BigRat::zero();
    let mut pr_ideal_t = BigRat::zero();
    let mut accept_set = Vec::new();
    for k in &keys {
        let p = map_r.get(k).cloned().unwrap_or_else(BigRat::zero);
        let q = map_i.get(k).cloned().unwrap_or_else(BigRat::zero);
        if p.gt(&q) {
            accept_set.push(labels.get(k).copied().unwrap_or(*k).to_string());
            pr_real_t = pr_real_t.add(&p);
            pr_ideal_t = pr_ideal_t.add(&q);
        }
    }
    let adv_check = pr_real_t.abs_diff(&pr_ideal_t);
    if adv_check != tvd {
        return None;
    }

    let summary = format!(
        "Reduction bound falsified on `{target_name}`: exact finite-domain TVD = {} ({:.4}) strictly exceeds claimed bound {} ({:.4}).",
        tvd.fmt_exact(),
        tvd.as_f64(),
        claimed.fmt_exact(),
        claimed.as_f64()
    );
    let repairs = vec![
        format!(
            "Correct the claimed reduction bound to account for the exact loss >= {} (or condition the hybrid transition on the missing freshness/non-collision event).",
            tvd.fmt_exact()
        ),
        "Re-check probability arithmetic in the game-hop chain before attempting Lean 4 certification.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_REDUCTION_FALSIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::BoundFalsified,
        attack_id,
        &repairs,
    );

    Some(AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "ReductionCounterexample".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!(
                "Evaluate exact rational TVD over {} finite-domain outcomes: {} ({:.6})",
                keys.len(),
                tvd.fmt_exact(),
                tvd.as_f64()
            ),
            format!(
                "Optimal distinguisher event T = {accept_set:?}: Pr[T|Real] = {}, Pr[T|Ideal] = {}",
                pr_real_t.fmt_exact(),
                pr_ideal_t.fmt_exact()
            ),
            format!(
                "Exact check {} > {} -> COUNTEREXAMPLE VERIFIED!",
                tvd.fmt_exact(),
                claimed.fmt_exact()
            ),
        ],
        recovered_secret: None,
        observed_advantage: Some(tvd.as_f64()),
        claimed_bound: Some(claimed.as_f64()),
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::StaticAudit),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    })
}

/// Canonical symbolic multivariate polynomial `sum_i coeff_i * prod_j atom_j^{e_ij}`.
type FactorKey = BTreeMap<String, u32>;
type SymPoly = BTreeMap<FactorKey, BigRat>;

/// Canonical symbolic rational function `num / den` (`den != 0`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct SymRat {
    num: SymPoly,
    den: SymPoly,
}

enum SymEval {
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

fn sym_one() -> SymPoly {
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
    fn zero() -> Self {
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

    fn from_const(c: BigRat) -> Self {
        Self::from_poly(sym_const(c))
    }

    fn from_atom(name: String) -> Self {
        Self::from_poly(sym_atom(name))
    }

    fn neg(&self) -> Self {
        Self {
            num: sym_neg(&self.num),
            den: self.den.clone(),
        }
    }

    fn add(&self, rhs: &Self) -> Option<Self> {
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

    fn mul(&self, rhs: &Self) -> Option<Self> {
        if self.num.is_empty() || rhs.num.is_empty() {
            return Some(Self::zero());
        }
        let num = sym_mul(&self.num, &rhs.num)?;
        let den = sym_mul(&self.den, &rhs.den)?;
        Some(sym_rat_normalize(num, den))
    }

    fn div(&self, rhs: &Self) -> SymEval {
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

    fn as_const(&self) -> Option<BigRat> {
        if self.num.is_empty() {
            return Some(BigRat::zero());
        }
        let n = sym_as_const(&self.num)?;
        let d = sym_as_const(&self.den)?;
        n.div(&d)
    }
}

const MAX_SYM_DEPTH: usize = 32;

struct SymEnv<'a> {
    consts: &'a BTreeMap<String, &'a Expr>,
    prefix: &'a [String],
}

impl<'a> SymEnv<'a> {
    fn lookup_const(&self, name: &str) -> Option<(String, &'a Expr)> {
        for depth in (1..=self.prefix.len()).rev() {
            let qual = format!("{}.{name}", self.prefix[..depth].join("."));
            if let Some(expr) = self.consts.get(&qual) {
                return Some((qual, *expr));
            }
        }
        self.consts.get(name).map(|expr| (name.to_string(), *expr))
    }
}

fn eval_sym_bool_env(
    expr: &Expr,
    env: &SymEnv<'_>,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> Option<bool> {
    if depth > MAX_SYM_DEPTH {
        return None;
    }
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_sym_bool_env(&inner.node, env, visiting, depth + 1)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let l = eval_sym_bool_env(&lhs.node, env, visiting, depth + 1);
            if l == Some(false) {
                return Some(false);
            }
            let r = eval_sym_bool_env(&rhs.node, env, visiting, depth + 1);
            match (l, r) {
                (Some(true), Some(true)) => Some(true),
                (_, Some(false)) => Some(false),
                _ => None,
            }
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let l = eval_sym_bool_env(&lhs.node, env, visiting, depth + 1);
            if l == Some(true) {
                return Some(true);
            }
            let r = eval_sym_bool_env(&rhs.node, env, visiting, depth + 1);
            match (l, r) {
                (Some(false), Some(false)) => Some(false),
                (_, Some(true)) => Some(true),
                _ => None,
            }
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) =>
        {
            let SymEval::Val(l) = eval_sym_env(&lhs.node, env, visiting, depth + 1) else {
                return None;
            };
            let SymEval::Val(r) = eval_sym_env(&rhs.node, env, visiting, depth + 1) else {
                return None;
            };
            match (l.as_const(), r.as_const()) {
                (Some(lc), Some(rc)) => {
                    let ord = lc.cmp_rat(&rc);
                    Some(match op {
                        BinOp::Eq => ord.is_eq(),
                        BinOp::Ne => ord.is_ne(),
                        BinOp::Lt => ord.is_lt(),
                        BinOp::Le => ord.is_le(),
                        BinOp::Gt => ord.is_gt(),
                        BinOp::Ge => ord.is_ge(),
                        _ => unreachable!(),
                    })
                }
                _ if matches!(op, BinOp::Eq) && l == r => Some(true),
                _ => None,
            }
        }
        Expr::Ident(s) => {
            let (qual, val_expr) = env.lookup_const(s)?;
            if !visiting.insert(qual.clone()) {
                return None;
            }
            let res = eval_sym_bool_env(val_expr, env, visiting, depth + 1);
            visiting.remove(&qual);
            res
        }
        _ => None,
    }
}

fn sym_pow_expand(base: &SymRat, exp: &SymRat) -> SymEval {
    // Handle exact non-negative integer exponents first.
    if let Some(rc) = exp.as_const() {
        if rc.den.is_one() && !rc.num.is_negative() {
            if let Some(e) = rc.num.to_u32() {
                if let Some(lc) = base.as_const() {
                    return match lc.pow_u32(e) {
                        Some(p) => SymEval::Val(SymRat::from_const(p)),
                        None => SymEval::Unknown,
                    };
                }
                if e == 0 {
                    return SymEval::Val(SymRat::from_const(BigRat::one()));
                }
                if e <= 16 && base.num.len() <= 8 && base.den.len() <= 8 {
                    let mut acc = SymRat::from_const(BigRat::one());
                    for _ in 0..e {
                        match acc.mul(base) {
                            Some(next) => acc = next,
                            None => return SymEval::Unknown,
                        }
                    }
                    return SymEval::Val(acc);
                }
            }
        }
    }
    // Zero base: 0^c = 0 for positive constant c; fail closed for symbolic/non-positive exponents.
    if base.as_const().is_some_and(|c| c.is_zero()) {
        return match exp.as_const() {
            Some(rc) if rc.is_pos() => SymEval::Val(SymRat::zero()),
            _ => SymEval::Unknown,
        };
    }
    // Apply exponent-addition law: b^(e1 + e2 + ...) == prod_i b^(e_i) for polynomial exponents.
    if exp.den == sym_one() && !exp.num.is_empty() && exp.num.len() <= 16 {
        let base_str = format_sym_rat_compact(base);
        let mut acc = SymRat::from_const(BigRat::one());
        for (fk, coeff) in &exp.num {
            let factor = if fk.is_empty() && coeff.den.is_one() && !coeff.num.is_negative() {
                let Some(e) = coeff.num.to_u32() else {
                    return SymEval::Unknown;
                };
                if e > 16 || base.num.len() > 8 || base.den.len() > 8 {
                    return SymEval::Unknown;
                }
                let mut p = SymRat::from_const(BigRat::one());
                for _ in 0..e {
                    match p.mul(base) {
                        Some(next) => p = next,
                        None => return SymEval::Unknown,
                    }
                }
                p
            } else {
                let mut single = BTreeMap::new();
                single.insert(fk.clone(), coeff.clone());
                SymRat::from_atom(format!("__pow({base_str},{})", format_sym_compact(&single)))
            };
            match acc.mul(&factor) {
                Some(next) => acc = next,
                None => return SymEval::Unknown,
            }
        }
        return SymEval::Val(acc);
    }
    SymEval::Val(SymRat::from_atom(format!(
        "__pow({},{})",
        format_sym_rat_compact(base),
        format_sym_rat_compact(exp)
    )))
}

fn eval_sym_env(
    expr: &Expr,
    env: &SymEnv<'_>,
    visiting: &mut BTreeSet<String>,
    depth: usize,
) -> SymEval {
    if depth > MAX_SYM_DEPTH {
        return SymEval::Unknown;
    }
    match expr {
        Expr::Int(n) => SymEval::Val(SymRat::from_const(BigRat::from_bigint(BigInt::from(*n)))),
        Expr::BigInt(raw) => match parse_bigint_literal(raw) {
            Some(n) => SymEval::Val(SymRat::from_const(BigRat::from_bigint(n))),
            None => SymEval::Unknown,
        },
        Expr::Float(f) => match parse_decimal_rat(*f) {
            Some(r) => SymEval::Val(SymRat::from_const(r)),
            None => SymEval::Unknown,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match eval_sym_env(&inner.node, env, visiting, depth + 1) {
            SymEval::Val(sr) => SymEval::Val(sr.neg()),
            err => err,
        },
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.add(&r).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.add(&r.neg()).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.mul(&r).map_or(SymEval::Unknown, SymEval::Val)
        }
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            l.div(&r)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let l = match eval_sym_env(&lhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            let r = match eval_sym_env(&rhs.node, env, visiting, depth + 1) {
                SymEval::Val(v) => v,
                err => return err,
            };
            sym_pow_expand(&l, &r)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => match eval_sym_bool_env(&cond.node, env, visiting, depth + 1) {
            Some(true) => eval_sym_env(&then_expr.node, env, visiting, depth + 1),
            Some(false) => eval_sym_env(&else_expr.node, env, visiting, depth + 1),
            None => {
                let SymEval::Val(t) = eval_sym_env(&then_expr.node, env, visiting, depth + 1)
                else {
                    return SymEval::Unknown;
                };
                let SymEval::Val(e) = eval_sym_env(&else_expr.node, env, visiting, depth + 1)
                else {
                    return SymEval::Unknown;
                };
                if t == e {
                    SymEval::Val(t)
                } else {
                    SymEval::Unknown
                }
            }
        },
        Expr::Ident(s) => {
            if let Some((qual, val_expr)) = env.lookup_const(s) {
                if visiting.insert(qual.clone()) {
                    let res = eval_sym_env(val_expr, env, visiting, depth + 1);
                    visiting.remove(&qual);
                    return res;
                }
            }
            SymEval::Val(SymRat::from_atom(s.clone()))
        }
        other @ Expr::Call { .. } => SymEval::Val(SymRat::from_atom(format_expr_compact(other))),
        // Fail closed on unmodeled expressions so we never emit a false verified BURNT.
        _ => SymEval::Unknown,
    }
}

fn format_sym_rat_compact(sr: &SymRat) -> String {
    if sr.den == sym_one() {
        format_sym_compact(&sr.num)
    } else {
        format!(
            "({})/({})",
            format_sym_compact(&sr.num),
            format_sym_compact(&sr.den)
        )
    }
}

fn format_sym_compact(e: &SymPoly) -> String {
    let mut parts = Vec::with_capacity(e.len());
    for (fk, coeff) in e {
        if fk.is_empty() {
            parts.push(coeff.fmt_exact());
        } else {
            let factors: Vec<String> = fk
                .iter()
                .map(|(a, exp)| {
                    if *exp == 1 {
                        a.clone()
                    } else {
                        format!("{a}^{exp}")
                    }
                })
                .collect();
            let fstr = factors.join("*");
            if *coeff == BigRat::one() {
                parts.push(fstr);
            } else {
                parts.push(format!("({})*{fstr}", coeff.fmt_exact()));
            }
        }
    }
    parts.join("+")
}

fn eval_exact_rat_env(expr: &Expr, env: &SymEnv<'_>) -> Option<BigRat> {
    let mut visiting = BTreeSet::new();
    match eval_sym_env(expr, env, &mut visiting, 0) {
        SymEval::Val(sr) => sr.as_const(),
        SymEval::DivByZero | SymEval::Unknown => None,
    }
}

// ---------------------------------------------------------------------------
// Finite-Domain Exact Game Distribution Evaluator (`AUD-CA-1`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum GameVal {
    Bool(bool),
    Int(BigInt),
    ModInt { val: BigInt, modulus: BigInt },
    Str(String),
    Tuple(Vec<GameVal>),
    List(Vec<GameVal>),
    Unit,
}

impl GameVal {
    fn mod_int(val: BigInt, modulus: BigInt) -> Option<Self> {
        if modulus <= BigInt::zero() {
            return None;
        }
        let norm = val.mod_floor(&modulus);
        Some(GameVal::ModInt { val: norm, modulus })
    }

    /// Injective tagged length-prefixed encoding so distinct values (including
    /// strings containing quotes, commas, or parens inside tuples) never collide.
    fn canonical_key(&self) -> String {
        match self {
            GameVal::Bool(b) => if *b { "B1" } else { "B0" }.to_string(),
            GameVal::Int(n) => format!("I{n};"),
            GameVal::ModInt { val, modulus } => format!("M{modulus}:{val};"),
            GameVal::Str(s) => format!("S{}:{s};", s.len()),
            GameVal::Tuple(xs) => {
                let inner: String = xs.iter().map(GameVal::canonical_key).collect();
                format!("T{}({inner})", xs.len())
            }
            GameVal::List(xs) => {
                let inner: String = xs.iter().map(GameVal::canonical_key).collect();
                format!("L{}[{inner}]", xs.len())
            }
            GameVal::Unit => "U".to_string(),
        }
    }

    fn label(&self) -> String {
        match self {
            GameVal::Bool(b) => b.to_string(),
            GameVal::Int(n) => n.to_string(),
            GameVal::ModInt { val, .. } => val.to_string(),
            GameVal::Str(s) => format!("{s:?}"),
            GameVal::Tuple(xs) => {
                let inner: Vec<String> = xs.iter().map(GameVal::label).collect();
                format!("({})", inner.join(", "))
            }
            GameVal::List(xs) => {
                let inner: Vec<String> = xs.iter().map(GameVal::label).collect();
                format!("[{}]", inner.join(", "))
            }
            GameVal::Unit => "()".to_string(),
        }
    }
}

struct FiniteGameDef<'a> {
    params: &'a [Param],
    has_base_or_patches: bool,
    body: &'a [Spanned<Stmt>],
}

const MAX_GAME_OUTCOMES: usize = 1024;
const MAX_SINGLE_SAMPLE: usize = 64;
const MAX_GAME_STEPS: usize = 10_000;

fn collect_games<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, FiniteGameDef<'a>>,
) {
    for d in decls {
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_games(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_games(body, prefix, out);
            }
            TopDecl::Game {
                name,
                params,
                base,
                patches,
                body,
                ..
            } => {
                let qual = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                out.insert(
                    qual,
                    FiniteGameDef {
                        params,
                        has_base_or_patches: base.is_some() || !patches.is_empty(),
                        body,
                    },
                );
            }
            TopDecl::Assumption { games, .. } => collect_games(games, prefix, out),
            _ => {}
        }
    }
}

fn collect_consts<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, &'a Expr>,
) {
    for d in decls {
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_consts(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_consts(body, prefix, out);
            }
            TopDecl::Const { name, value, .. } => {
                let qual = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                out.insert(qual, &value.node);
            }
            _ => {}
        }
    }
}

fn dedup_game_vals(vals: Vec<GameVal>) -> Vec<GameVal> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(vals.len());
    for v in vals {
        if seen.insert(v.canonical_key()) {
            out.push(v);
        }
    }
    out
}

fn eval_game_domain(expr: &Expr, env: &BTreeMap<String, GameVal>) -> Option<Vec<GameVal>> {
    match expr {
        Expr::Ident(s) if s == "Bool" => Some(vec![GameVal::Bool(false), GameVal::Bool(true)]),
        Expr::Ident(s) if s == "Byte" => None, // 256 > MAX_SINGLE_SAMPLE
        Expr::Ident(s) => {
            if let Some(rest) = s.strip_prefix("Z_") {
                let n = rest.parse::<usize>().ok()?;
                if n == 0 || n > MAX_SINGLE_SAMPLE {
                    return None;
                }
                let modulus = BigInt::from(n);
                return (0..n)
                    .map(|i| GameVal::mod_int(BigInt::from(i), modulus.clone()))
                    .collect();
            }
            None
        }
        Expr::Call { callee, args, .. } if args.len() == 1 => {
            let Expr::Ident(fn_name) = &callee.node else {
                return None;
            };
            let arg = &args[0].value.node;
            match fn_name.as_str() {
                "Bits" => {
                    let GameVal::Int(w_bi) = eval_game_expr(arg, env)? else {
                        return None;
                    };
                    let w = w_bi.to_u32()?;
                    if w == 0 || w > 6 {
                        return None;
                    }
                    let count = 1usize << w;
                    Some((0..count).map(|i| GameVal::Int(BigInt::from(i))).collect())
                }
                "Z" => {
                    let GameVal::Int(n_bi) = eval_game_expr(arg, env)? else {
                        return None;
                    };
                    let n = n_bi.to_usize()?;
                    if n == 0 || n > MAX_SINGLE_SAMPLE {
                        return None;
                    }
                    let modulus = BigInt::from(n);
                    (0..n)
                        .map(|i| GameVal::mod_int(BigInt::from(i), modulus.clone()))
                        .collect()
                }
                "uniform" => match arg {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let GameVal::Int(lo) = eval_game_expr(&start.node, env)? else {
                            return None;
                        };
                        let GameVal::Int(hi) = eval_game_expr(&end.node, env)? else {
                            return None;
                        };
                        let lo_i = lo.to_i64()?;
                        let hi_i = hi.to_i64()?;
                        let stop = if *inclusive { hi_i.checked_add(1)? } else { hi_i };
                        if stop <= lo_i || (stop - lo_i) as usize > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        Some((lo_i..stop).map(|i| GameVal::Int(BigInt::from(i))).collect())
                    }
                    Expr::Set(xs) => {
                        if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        let vals = xs
                            .iter()
                            .map(|e| eval_game_expr(&e.node, env))
                            .collect::<Option<Vec<_>>>()?;
                        Some(dedup_game_vals(vals))
                    }
                    Expr::List(xs) => {
                        if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                            return None;
                        }
                        xs.iter().map(|e| eval_game_expr(&e.node, env)).collect()
                    }
                    other => eval_game_domain(other, env),
                },
                _ => None,
            }
        }
        Expr::Set(xs) => {
            if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                return None;
            }
            let vals = xs
                .iter()
                .map(|e| eval_game_expr(&e.node, env))
                .collect::<Option<Vec<_>>>()?;
            Some(dedup_game_vals(vals))
        }
        Expr::List(xs) => {
            if xs.is_empty() || xs.len() > MAX_SINGLE_SAMPLE {
                return None;
            }
            xs.iter().map(|e| eval_game_expr(&e.node, env)).collect()
        }
        _ => None,
    }
}

fn eval_game_expr(expr: &Expr, env: &BTreeMap<String, GameVal>) -> Option<GameVal> {
    match expr {
        Expr::Bool(b) => Some(GameVal::Bool(*b)),
        Expr::Int(n) => Some(GameVal::Int(BigInt::from(*n))),
        Expr::BigInt(s) => Some(GameVal::Int(parse_bigint_literal(s)?)),
        Expr::Str(s) => Some(GameVal::Str(s.clone())),
        Expr::Ident(s) => env.get(s).cloned(),
        Expr::InlineSample(_) => None,
        Expr::Tuple(xs) => Some(GameVal::Tuple(
            xs.iter().map(|x| eval_game_expr(&x.node, env)).collect::<Option<Vec<_>>>()?,
        )),
        Expr::List(xs) => Some(GameVal::List(
            xs.iter().map(|x| eval_game_expr(&x.node, env)).collect::<Option<Vec<_>>>()?,
        )),
        Expr::Unary { op, expr: inner } => {
            let v = eval_game_expr(&inner.node, env)?;
            match (op, v) {
                (UnaryOp::Neg, GameVal::Int(n)) => Some(GameVal::Int(-n)),
                (UnaryOp::Neg, GameVal::ModInt { val, modulus }) => {
                    GameVal::mod_int(-val, modulus)
                }
                (UnaryOp::Not, GameVal::Bool(b)) => Some(GameVal::Bool(!b)),
                _ => None,
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_game_expr(&lhs.node, env)?;
            let r = eval_game_expr(&rhs.node, env)?;
            match (op, l, r) {
                (BinOp::Add, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a + b)),
                (
                    BinOp::Add,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a + b, m1),
                (BinOp::Add, GameVal::ModInt { val: a, modulus }, GameVal::Int(b))
                | (BinOp::Add, GameVal::Int(b), GameVal::ModInt { val: a, modulus }) => {
                    GameVal::mod_int(a + b, modulus)
                }
                (BinOp::Sub, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a - b)),
                (
                    BinOp::Sub,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a - b, m1),
                (BinOp::Sub, GameVal::ModInt { val: a, modulus }, GameVal::Int(b)) => {
                    GameVal::mod_int(a - b, modulus)
                }
                (BinOp::Sub, GameVal::Int(a), GameVal::ModInt { val: b, modulus }) => {
                    GameVal::mod_int(a - b, modulus)
                }
                (BinOp::Mul, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a * b)),
                (
                    BinOp::Mul,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => GameVal::mod_int(a * b, m1),
                (BinOp::Mul, GameVal::ModInt { val: a, modulus }, GameVal::Int(b))
                | (BinOp::Mul, GameVal::Int(b), GameVal::ModInt { val: a, modulus }) => {
                    GameVal::mod_int(a * b, modulus)
                }
                (BinOp::Pow, GameVal::ModInt { val: a, modulus }, GameVal::Int(e))
                    if !e.is_negative() =>
                {
                    GameVal::mod_int(a.modpow(&e, &modulus), modulus)
                }
                (BinOp::Mod, GameVal::Int(a), GameVal::Int(b)) if !b.is_zero() => {
                    Some(GameVal::Int(a.mod_floor(&b)))
                }
                (BinOp::Mod, GameVal::ModInt { val: a, .. }, GameVal::Int(b)) if !b.is_zero() => {
                    Some(GameVal::Int(a.mod_floor(&b)))
                }
                (BinOp::Xor, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a ^ b)),
                (BinOp::Xor, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a ^ b)),
                (BinOp::BitAnd, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a & b)),
                (BinOp::BitOr, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Int(a | b)),
                (BinOp::Eq, a, b) => Some(GameVal::Bool(a == b)),
                (BinOp::Ne, a, b) => Some(GameVal::Bool(a != b)),
                (BinOp::Lt, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a < b)),
                (BinOp::Le, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a <= b)),
                (BinOp::Gt, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a > b)),
                (BinOp::Ge, GameVal::Int(a), GameVal::Int(b)) => Some(GameVal::Bool(a >= b)),
                (
                    BinOp::Lt,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a < b)),
                (
                    BinOp::Le,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a <= b)),
                (
                    BinOp::Gt,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a > b)),
                (
                    BinOp::Ge,
                    GameVal::ModInt {
                        val: a,
                        modulus: m1,
                    },
                    GameVal::ModInt {
                        val: b,
                        modulus: m2,
                    },
                ) if m1 == m2 => Some(GameVal::Bool(a >= b)),
                (BinOp::And, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a && b)),
                (BinOp::Or, GameVal::Bool(a), GameVal::Bool(b)) => Some(GameVal::Bool(a || b)),
                _ => None,
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let GameVal::Bool(c) = eval_game_expr(&cond.node, env)? else {
                return None;
            };
            if c {
                eval_game_expr(&then_expr.node, env)
            } else {
                eval_game_expr(&else_expr.node, env)
            }
        }
        _ => None,
    }
}

fn bind_game_pattern(pat: &Pattern, val: GameVal, env: &mut BTreeMap<String, GameVal>) -> Option<()> {
    match pat {
        Pattern::Ident(s) => {
            env.insert(s.clone(), val);
            Some(())
        }
        Pattern::Wildcard => Some(()),
        Pattern::Tuple(ps) => match val {
            GameVal::Tuple(vs) if ps.len() == vs.len() => {
                for (p, v) in ps.iter().zip(vs) {
                    bind_game_pattern(p, v, env)?;
                }
                Some(())
            }
            _ => None,
        },
        _ => None,
    }
}

fn eval_game_stmts(
    stmts: &[Spanned<Stmt>],
    env: BTreeMap<String, GameVal>,
    weight: BigRat,
    steps: &mut usize,
    branches: &mut usize,
    out: &mut BTreeMap<GameVal, BigRat>,
) -> Option<()> {
    if stmts.is_empty() {
        let entry = out.entry(GameVal::Unit).or_insert_with(BigRat::zero);
        *entry = entry.add(&weight);
        return Some(());
    }
    *steps += 1;
    if *steps > MAX_GAME_STEPS {
        return None;
    }
    let head = &stmts[0].node;
    let tail = &stmts[1..];
    match head {
        Stmt::Assign { pattern, value, .. } => {
            let v = eval_game_expr(&value.node, &env)?;
            let mut next = env;
            bind_game_pattern(pattern, v, &mut next)?;
            eval_game_stmts(tail, next, weight, steps, branches, out)
        }
        Stmt::Sample { pattern, dist } => {
            let dom = eval_game_domain(&dist.node, &env)?;
            if dom.is_empty() {
                return None;
            }
            let new_branches = branches.checked_mul(dom.len())?;
            if new_branches > MAX_GAME_OUTCOMES {
                return None;
            }
            *branches = new_branches;
            let per = weight.div(&BigRat::from_bigint(BigInt::from(dom.len())))?;
            for val in dom {
                let mut next = env.clone();
                bind_game_pattern(pattern, val, &mut next)?;
                eval_game_stmts(tail, next, per.clone(), steps, branches, out)?;
            }
            Some(())
        }
        Stmt::Return(Some(e)) | Stmt::Output(e) => {
            let v = eval_game_expr(&e.node, &env)?;
            let entry = out.entry(v).or_insert_with(BigRat::zero);
            *entry = entry.add(&weight);
            Some(())
        }
        Stmt::Return(None) => {
            let entry = out.entry(GameVal::Unit).or_insert_with(BigRat::zero);
            *entry = entry.add(&weight);
            Some(())
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let GameVal::Bool(c) = eval_game_expr(&cond.node, &env)? else {
                return None;
            };
            let mut seq = Vec::new();
            if c {
                seq.extend_from_slice(then_branch);
            } else if let Some(eb) = else_branch {
                seq.extend_from_slice(eb);
            }
            seq.extend_from_slice(tail);
            eval_game_stmts(&seq, env, weight, steps, branches, out)
        }
        _ => None,
    }
}

/// Reason finite-domain exact TVD evaluation was skipped for a game pair (`Opus:RT-4-3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FiniteGameSkipReason {
    /// One or both games declare formal parameters (e.g. `game Real(m: Z_7)`).
    ParameterizedGame {
        left_game: String,
        right_game: String,
        left_params: Vec<String>,
        right_params: Vec<String>,
    },
    /// One or both games use `base` / `with:` patches not expanded before evaluation.
    PatchedOrDerivedGame {
        left_game: String,
        right_game: String,
    },
    /// One or both games exceeded finite-domain bounds or used unsupported constructs.
    UnmodeledDomain {
        left_game: String,
        right_game: String,
    },
}

/// Record of a theorem whose finite-domain exact TVD falsification was skipped (`Opus:RT-4-3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedFiniteGameCheck {
    pub theorem_name: String,
    pub span: Span,
    pub reason: FiniteGameSkipReason,
}

impl SkippedFiniteGameCheck {
    pub fn is_parameterized(&self) -> bool {
        matches!(self.reason, FiniteGameSkipReason::ParameterizedGame { .. })
    }

    pub fn format_skip_reason(&self) -> String {
        match &self.reason {
            FiniteGameSkipReason::ParameterizedGame {
                left_game,
                right_game,
                left_params,
                right_params,
            } => {
                let mut parts = Vec::new();
                if !left_params.is_empty() {
                    parts.push(format!("{left_game}({})", left_params.join(", ")));
                }
                if !right_params.is_empty() {
                    parts.push(format!("{right_game}({})", right_params.join(", ")));
                }
                format!(
                    "finite-domain TVD check skipped (unverified): parameterized game(s) {}",
                    parts.join(", ")
                )
            }
            FiniteGameSkipReason::PatchedOrDerivedGame {
                left_game,
                right_game,
            } => format!(
                "finite-domain TVD check skipped (unverified): patched/derived game pair `{left_game}` vs `{right_game}`"
            ),
            FiniteGameSkipReason::UnmodeledDomain {
                left_game,
                right_game,
            } => format!(
                "finite-domain TVD check skipped (unverified): unmodeled or unbounded domain in `{left_game}` vs `{right_game}`"
            ),
        }
    }
}

/// Detailed result of finite-domain & bound-loss reduction falsification (`Opus:RT-4-3`).
#[derive(Debug, Clone)]
pub struct ReductionFalsifyReport {
    pub witnesses: Vec<AttackWitness>,
    pub skipped_games: Vec<SkippedFiniteGameCheck>,
}

enum GameDistOutcome {
    Evaluated(Vec<(String, String, BigRat)>),
    SkippedParameterized(Vec<String>),
    SkippedPatched,
    SkippedUnmodeled,
}

fn eval_finite_game_dist_status(game: &FiniteGameDef<'_>) -> GameDistOutcome {
    if !game.params.is_empty() {
        return GameDistOutcome::SkippedParameterized(
            game.params.iter().map(|p| p.name.clone()).collect(),
        );
    }
    if game.has_base_or_patches {
        return GameDistOutcome::SkippedPatched;
    }
    let mut out = BTreeMap::new();
    let mut steps = 0usize;
    let mut branches = 1usize;
    if eval_game_stmts(
        game.body,
        BTreeMap::new(),
        BigRat::one(),
        &mut steps,
        &mut branches,
        &mut out,
    )
    .is_none()
        || out.is_empty()
    {
        return GameDistOutcome::SkippedUnmodeled;
    }
    // Sanity check: total probability mass must equal 1.
    let mut total = BigRat::zero();
    for p in out.values() {
        total = total.add(p);
    }
    if total != BigRat::one() {
        return GameDistOutcome::SkippedUnmodeled;
    }
    GameDistOutcome::Evaluated(
        out.into_iter()
            .map(|(k, v)| (k.canonical_key(), k.label(), v))
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// Top-level Reduction Scanner
// ---------------------------------------------------------------------------

/// Scan all `Theorem` and `Lemma` declarations in `TypedIr` for falsifiable reduction bounds.
pub fn falsify_reductions(ir: &TypedIr) -> Vec<AttackWitness> {
    falsify_reductions_with_status(ir).witnesses
}

/// Scan all `Theorem` and `Lemma` declarations in `TypedIr`, keeping verified counterexample
/// witnesses separate from explicitly skipped (unverified) finite-domain game checks.
pub fn falsify_reductions_with_status(ir: &TypedIr) -> ReductionFalsifyReport {
    let mut witnesses = Vec::new();
    let mut skipped_games = Vec::new();
    let mut games = BTreeMap::new();
    collect_games(&ir.ast.items, &[], &mut games);
    let mut consts = BTreeMap::new();
    collect_consts(&ir.ast.items, &[], &mut consts);

    let mut decls = Vec::new();
    collect_top_decls_scoped(&ir.ast.items, &[], &mut decls);

    for (prefix, decl) in decls {
        match &decl.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                ..
            }
            | TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => {
                inspect_theorem(
                    name,
                    headers,
                    proof,
                    decl.span,
                    &prefix,
                    &games,
                    &consts,
                    &mut witnesses,
                    &mut skipped_games,
                );
            }
            _ => {}
        }
    }
    ReductionFalsifyReport {
        witnesses,
        skipped_games,
    }
}

fn collect_top_decls_scoped<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<(Vec<String>, &'a Spanned<TopDecl>)>,
) {
    for d in decls {
        out.push((prefix.to_vec(), d));
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_top_decls_scoped(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_top_decls_scoped(body, prefix, out);
            }
            TopDecl::Assumption { games, .. } => {
                collect_top_decls_scoped(games, prefix, out);
            }
            _ => {}
        }
    }
}

fn lookup_game<'a>(
    games: &'a BTreeMap<String, FiniteGameDef<'a>>,
    prefix: &[String],
    name: &str,
) -> Option<&'a FiniteGameDef<'a>> {
    for depth in (1..=prefix.len()).rev() {
        let qual = format!("{}.{name}", prefix[..depth].join("."));
        if let Some(g) = games.get(&qual) {
            return Some(g);
        }
    }
    games.get(name)
}

#[allow(clippy::too_many_arguments)]
fn inspect_theorem(
    name: &str,
    headers: &TheoremHeaders,
    proof: &[Spanned<ProofItem>],
    span: Span,
    prefix: &[String],
    games: &BTreeMap<String, FiniteGameDef<'_>>,
    consts: &BTreeMap<String, &Expr>,
    witnesses: &mut Vec<AttackWitness>,
    skipped_games: &mut Vec<SkippedFiniteGameCheck>,
) {
    let sym_env = SymEnv { consts, prefix };
    let bound_expr = headers.bound.as_ref().map(|b| &b.node);
    let bound_rat = bound_expr.and_then(|e| eval_exact_rat_env(e, &sym_env));
    let bound_is_negl = bound_expr.is_some_and(is_negl_expr);
    let bound_is_zero = bound_rat.as_ref().is_some_and(BigRat::is_zero);

    let mut hop_chains: Vec<Vec<&HopStep>> = Vec::new();
    let mut check_bounds: Vec<(&Expr, &Expr, Span)> = Vec::new();
    collect_proof_details(proof, &mut hop_chains, &mut check_bounds);

    // 1. Explicit CheckBound concrete rational violations (e.g., `check_bound 1/4 <= 0`).
    for (lhs, rhs, cb_span) in check_bounds {
        if let Some(lhs_r) = eval_exact_rat_env(lhs, &sym_env) {
            let rhs_opt = eval_exact_rat_env(rhs, &sym_env).or_else(|| {
                if is_negl_expr(rhs) && lhs_r.is_pos() {
                    Some(BigRat::zero())
                } else {
                    None
                }
            });
            if let Some(rhs_r) = rhs_opt {
                if lhs_r.gt(&rhs_r) {
                    witnesses.push(witness_from_rat_violation(
                        name, cb_span, &lhs_r, &rhs_r, "check_bound",
                    ));
                    return;
                }
            }
        }
    }

    // 2. Real finite-domain game-equivalence falsification (`AUD-CA-1`).
    if let Some(claim_expr) = headers.claim.as_ref().map(|c| &c.node) {
        if let Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } = claim_expr
        {
            if let (Some(l_name), Some(r_name)) =
                (game_endpoint_name(&lhs.node), game_endpoint_name(&rhs.node))
            {
                if let (Some(lg), Some(rg)) =
                    (lookup_game(games, prefix, l_name), lookup_game(games, prefix, r_name))
                {
                    match (eval_finite_game_dist_status(lg), eval_finite_game_dist_status(rg)) {
                        (
                            GameDistOutcome::Evaluated(dist_l),
                            GameDistOutcome::Evaluated(dist_r),
                        ) => {
                            let target_bound = bound_rat
                                .clone()
                                .or_else(|| if bound_is_negl { Some(BigRat::zero()) } else { None });
                            if let Some(ref tb) = target_bound {
                                if let Some(w) = falsify_finite_dist_named(
                                    "RED-FINITE-TVD",
                                    name,
                                    span,
                                    tb,
                                    &dist_l,
                                    &dist_r,
                                ) {
                                    witnesses.push(w);
                                    return;
                                }
                            }
                        }
                        (l_out, r_out) => {
                            let any_patched = matches!(l_out, GameDistOutcome::SkippedPatched)
                                || matches!(r_out, GameDistOutcome::SkippedPatched);
                            let left_params = match l_out {
                                GameDistOutcome::SkippedParameterized(ps) => ps,
                                _ => Vec::new(),
                            };
                            let right_params = match r_out {
                                GameDistOutcome::SkippedParameterized(ps) => ps,
                                _ => Vec::new(),
                            };
                            let reason = if !left_params.is_empty() || !right_params.is_empty() {
                                FiniteGameSkipReason::ParameterizedGame {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                    left_params,
                                    right_params,
                                }
                            } else if any_patched {
                                FiniteGameSkipReason::PatchedOrDerivedGame {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                }
                            } else {
                                FiniteGameSkipReason::UnmodeledDomain {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                }
                            };
                            skipped_games.push(SkippedFiniteGameCheck {
                                theorem_name: name.to_string(),
                                span,
                                reason,
                            });
                        }
                    }
                }
            }
        }
    }

    // 3. Header bound vs individual hop losses and sequential hop-chain sums.
    for chain in &hop_chains {
        let mut chain_sum = BigRat::zero();
        let mut first_loss_span = span;
        let mut saw_positive_rat = false;
        for hop in chain {
            let Some(loss_expr) = &hop.loss else {
                continue;
            };
            if let Some(lr) = eval_exact_rat_env(&loss_expr.node, &sym_env) {
                if lr.is_pos() {
                    if !saw_positive_rat {
                        first_loss_span = loss_expr.span.merge(span);
                        saw_positive_rat = true;
                    }
                    chain_sum = chain_sum.add(&lr);
                    if let Some(ref br) = bound_rat {
                        if lr.gt(br) {
                            witnesses.push(witness_from_rat_violation(
                                name,
                                loss_expr.span.merge(span),
                                &lr,
                                br,
                                "hop loss",
                            ));
                            return;
                        }
                    } else if bound_is_negl {
                        witnesses.push(witness_from_rat_violation(
                            name,
                            loss_expr.span.merge(span),
                            &lr,
                            &BigRat::zero(),
                            "hop loss vs negl",
                        ));
                        return;
                    }
                }
            } else if bound_is_zero {
                // Non-zero symbolic loss (e.g., Adv(DDH(G)), q_H / (q_H + 1)) contradicts claimed
                // `bound: 0`. Identically-zero rational differences (e.g., `q_H - q_H`,
                // `(2*q_H)/(2*q_H+2) - q_H/(q_H+1)`, `q^(a+b) - q^a * q^b`) cancel above.
                // Division by zero, `0^sym`, non-constant `if`, or unmodeled expressions fail
                // closed without fabricating a verified falsification.
                let mut visiting = BTreeSet::new();
                let SymEval::Val(sr) = eval_sym_env(&loss_expr.node, &sym_env, &mut visiting, 0)
                else {
                    continue;
                };
                if sr.num.is_empty() {
                    continue;
                }
                let loss_text = format_expr_compact(&loss_expr.node);
                if !loss_text.trim().is_empty() && loss_text.trim() != "0" {
                    let summary = format!(
                        "Reduction bound falsified in `{name}`: header claims `bound: 0`, yet hop to `{}` incurs non-zero loss `{loss_text}`.",
                        format_expr_compact(&hop.target.node)
                    );
                    let repairs = vec![
                        format!("Add the dropped loss term `{loss_text}` to `{name}`'s declared `bound:` header."),
                        "Verify whether the hop genuinely collapses to 0 via perfect indistinguishability.".to_string(),
                    ];
                    let diag = make_witness_diagnostic(
                        "E_REDUCTION_FALSIFIED",
                        OvenVerdict::Burnt,
                        loss_expr.span,
                        summary.clone(),
                        BurnCause::BoundFalsified,
                        "RED-FINITE-TVD",
                        &repairs,
                    );
                    witnesses.push(AttackWitness {
                        attack_id: "RED-FINITE-TVD".to_string(),
                        attack_class: "ReductionCounterexample".to_string(),
                        target_name: name.to_string(),
                        summary,
                        reexecuted_verified: true,
                        trace_steps: vec![
                            format!("Header claims exact bound 0 in `{name}`"),
                            format!(
                                "Hop `{}` carries non-zero symbolic loss `{loss_text}`",
                                format_expr_compact(&hop.target.node)
                            ),
                            "Non-zero loss contradicts exact bound 0 -> VERIFIED!".to_string(),
                        ],
                        recovered_secret: None,
                        observed_advantage: None,
                        claimed_bound: Some(0.0),
                        goal: Some(AttackGoal::SoundnessBreak),
                        access_model: Some(AccessModel::StaticAudit),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: repairs,
                        diagnostic: diag,
                    });
                    return;
                }
            }
        }
        // Check cumulative sum of concrete positive hop losses along a single sequential chain.
        if saw_positive_rat {
            if let Some(ref br) = bound_rat {
                if chain_sum.gt(br) {
                    witnesses.push(witness_from_rat_violation(
                        name,
                        first_loss_span,
                        &chain_sum,
                        br,
                        "summed hop losses",
                    ));
                    return;
                }
            } else if bound_is_negl {
                witnesses.push(witness_from_rat_violation(
                    name,
                    first_loss_span,
                    &chain_sum,
                    &BigRat::zero(),
                    "summed hop losses vs negl",
                ));
                return;
            }
        }
    }
}

fn game_endpoint_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        _ => None,
    }
}

fn witness_from_rat_violation(
    target_name: &str,
    span: Span,
    loss: &BigRat,
    claimed: &BigRat,
    source_kind: &str,
) -> AttackWitness {
    let attack_id = if loss.is_quarter() {
        "RED-PSI-QUARTER"
    } else {
        "RED-FINITE-TVD"
    };
    let exceeds_prob = loss.gt(&BigRat::one());
    let summary = if exceeds_prob {
        format!(
            "Reduction bound falsified on `{target_name}`: exact {source_kind} = {} ({:.4}) exceeds claimed bound {} ({:.4}) and exceeds valid probability range [0, 1].",
            loss.fmt_exact(),
            loss.as_f64(),
            claimed.fmt_exact(),
            claimed.as_f64()
        )
    } else {
        format!(
            "Reduction bound falsified on `{target_name}`: exact {source_kind} = {} ({:.4}) strictly exceeds claimed bound {} ({:.4}).",
            loss.fmt_exact(),
            loss.as_f64(),
            claimed.fmt_exact(),
            claimed.as_f64()
        )
    };
    let repairs = vec![
        format!(
            "Correct the claimed reduction bound to account for the exact loss >= {} (or condition the hybrid transition on the missing freshness/non-collision event).",
            loss.fmt_exact()
        ),
        "Re-check probability arithmetic in the game-hop chain before attempting Lean 4 certification.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_REDUCTION_FALSIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::BoundFalsified,
        attack_id,
        &repairs,
    );
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "ReductionCounterexample".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Exact rational evaluation of {source_kind}: {}", loss.fmt_exact()),
            format!("Exact rational evaluation of claimed bound: {}", claimed.fmt_exact()),
            format!(
                "Exact check {} > {} -> COUNTEREXAMPLE VERIFIED!",
                loss.fmt_exact(),
                claimed.fmt_exact()
            ),
        ],
        recovered_secret: None,
        observed_advantage: Some(loss.as_f64()),
        claimed_bound: Some(claimed.as_f64()),
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::StaticAudit),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn collect_proof_details<'a>(
    proof: &'a [Spanned<ProofItem>],
    hop_chains: &mut Vec<Vec<&'a HopStep>>,
    check_bounds: &mut Vec<(&'a Expr, &'a Expr, Span)>,
) {
    let mut seq_hops: Vec<&'a HopStep> = Vec::new();
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                collect_proof_details(body, hop_chains, check_bounds);
            }
            ProofItem::HopChain { hops: chain, .. } => {
                seq_hops.extend(chain.iter());
            }
            ProofItem::CheckBound { lhs, rhs } => {
                check_bounds.push((&lhs.node, &rhs.node, item.span));
            }
            _ => {}
        }
    }
    if !seq_hops.is_empty() {
        hop_chains.push(seq_hops);
    }
}

fn is_negl_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "negl",
        Expr::Call { callee, .. } => {
            matches!(&callee.node, Expr::Ident(s) if s == "negl")
        }
        _ => false,
    }
}
