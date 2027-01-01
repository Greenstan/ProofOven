use std::collections::BTreeMap;

use super::exact_rat::ExactRat;
use super::format::canonical_assump_name;

// ============================================================================
// 1. Symbolic Advantage Keys & Polynomial Coefficients
// ============================================================================

/// A canonical key identifying a cryptographic advantage term `Adv(name)^(exp_num/exp_den)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AdvKey {
    pub name: String,
    pub exp_num: u32,
    pub exp_den: u32,
}

impl AdvKey {
    pub fn linear(name: impl Into<String>) -> Self {
        Self {
            name: canonical_assump_name(&name.into()),
            exp_num: 1,
            exp_den: 1,
        }
    }

    pub fn sqrt(name: impl Into<String>) -> Self {
        Self {
            name: canonical_assump_name(&name.into()),
            exp_num: 1,
            exp_den: 2,
        }
    }

    pub fn base_name(&self) -> &str {
        self.name.split('(').next().unwrap_or(&self.name)
    }

    pub fn root_exponent(&self) -> f64 {
        if self.exp_den == 0 {
            1.0
        } else {
            self.exp_num as f64 / self.exp_den as f64
        }
    }

    /// Exact rational comparison `self.exp_num / self.exp_den <= other.exp_num / other.exp_den`.
    pub fn root_exponent_le(&self, other: &AdvKey) -> bool {
        let sd = if self.exp_den == 0 { 1u128 } else { u128::from(self.exp_den) };
        let od = if other.exp_den == 0 { 1u128 } else { u128::from(other.exp_den) };
        u128::from(self.exp_num) * od <= u128::from(other.exp_num) * sd
    }

    pub fn matches_claim(&self, claim: &AdvKey) -> bool {
        // Require exact canonical assumption name match (case-insensitive) including any
        // type/group parameters — never wildcard bare `DDH` against `DDH(G)` (`AUD-PRV-2`).
        self.name.eq_ignore_ascii_case(&claim.name)
    }
}

/// Symbolic multiplier polynomial `sum_i coeff_i * prod_j var_j^(pow_j)` backed by
/// exact arbitrary-precision rationals (`exact_terms`), with `terms` kept synced as
/// `f64` approximations solely for concrete bit-security estimation & logging.
#[derive(Debug, Clone, Default)]
pub struct SymCoeff {
    /// Display/estimator `f64` mirror of `exact_terms` (NEVER used for soundness checks).
    pub terms: BTreeMap<BTreeMap<String, u32>, f64>,
    /// Authoritative exact rational coefficients keyed by monomial `(var -> exp)`.
    pub exact_terms: BTreeMap<BTreeMap<String, u32>, ExactRat>,
}

impl PartialEq for SymCoeff {
    fn eq(&self, other: &Self) -> bool {
        self.exact_terms == other.exact_terms
    }
}

impl Eq for SymCoeff {}

impl SymCoeff {
    pub(super) fn sync_f64_cache(&mut self) {
        self.exact_terms.retain(|_, v| !v.is_zero());
        self.terms.clear();
        for (mono, val) in &self.exact_terms {
            self.terms.insert(mono.clone(), val.to_f64());
        }
    }

    pub fn constant_exact(val: ExactRat) -> Self {
        let mut s = Self::default();
        if !val.is_zero() {
            s.exact_terms.insert(BTreeMap::new(), val);
            s.sync_f64_cache();
        }
        s
    }

    pub fn constant_int(val: i128) -> Self {
        Self::constant_exact(ExactRat::from_i128(val))
    }

    pub fn constant(val: f64) -> Self {
        Self::constant_exact(ExactRat::from_f64(val))
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut mono = BTreeMap::new();
        mono.insert(name.into(), 1);
        let mut s = Self::default();
        s.exact_terms.insert(mono, ExactRat::one());
        s.sync_f64_cache();
        s
    }

    pub fn is_zero(&self) -> bool {
        self.exact_terms.values().all(ExactRat::is_zero)
    }

    pub fn is_constant_one(&self) -> bool {
        self.exact_terms.len() == 1
            && self
                .exact_terms
                .get(&BTreeMap::new())
                .is_some_and(ExactRat::is_one)
    }

    pub fn has_negative_term(&self) -> bool {
        self.exact_terms.values().any(ExactRat::is_neg)
    }

    pub fn add_assign(&mut self, other: &SymCoeff) {
        for (mono, val) in &other.exact_terms {
            let next = match self.exact_terms.get(mono) {
                Some(existing) => existing.add(val),
                None => val.clone(),
            };
            if next.is_zero() {
                self.exact_terms.remove(mono);
            } else {
                self.exact_terms.insert(mono.clone(), next);
            }
        }
        self.sync_f64_cache();
    }

    pub fn scale_exact(&self, factor: &ExactRat) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        let mut out = Self::default();
        for (mono, val) in &self.exact_terms {
            let v = val.mul(factor);
            if !v.is_zero() {
                out.exact_terms.insert(mono.clone(), v);
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn scale(&self, factor: f64) -> Self {
        self.scale_exact(&ExactRat::from_f64(factor))
    }

    pub fn mul(&self, other: &SymCoeff) -> Self {
        let mut out = Self::default();
        for (m1, v1) in &self.exact_terms {
            for (m2, v2) in &other.exact_terms {
                let mut m = m1.clone();
                for (var, &pow) in m2 {
                    *m.entry(var.clone()).or_insert(0) += pow;
                }
                let prod = v1.mul(v2);
                let next = match out.exact_terms.get(&m) {
                    Some(existing) => existing.add(&prod),
                    None => prod,
                };
                if next.is_zero() {
                    out.exact_terms.remove(&m);
                } else {
                    out.exact_terms.insert(m, next);
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn max_with(&self, other: &SymCoeff) -> Self {
        let mut out = self.clone();
        for (mono, oval) in &other.exact_terms {
            match out.exact_terms.get_mut(mono) {
                Some(sval) => {
                    if oval > sval {
                        *sval = oval.clone();
                    }
                }
                None => {
                    if self.single_mono_dominated_by(mono, oval) {
                        out.exact_terms
                            .retain(|m, _| !mono_dominates(mono, m) || m == mono);
                        out.exact_terms.insert(mono.clone(), oval.clone());
                    } else if !self
                        .exact_terms
                        .iter()
                        .any(|(m, v)| mono_dominates(m, mono) && v >= oval)
                    {
                        out.exact_terms.insert(mono.clone(), oval.clone());
                    }
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    fn single_mono_dominated_by(&self, dom: &BTreeMap<String, u32>, dom_val: &ExactRat) -> bool {
        self.exact_terms
            .iter()
            .any(|(m, v)| m != dom && mono_dominates(dom, m) && dom_val >= v)
    }

    /// Exact rational check `self <= other` under the standard assumption that positive
    /// symbolic parameters (`delta`, `q_H`, `q`, `n`, `U`, ...) satisfy `var >= 1`.
    /// Rejects any negative term in `other` (`DEEP-LAT-05`), and splits consumption across
    /// exact matches plus dominating higher-degree monomials (`AUD-PRV-24`).
    pub fn is_le(&self, other: &SymCoeff) -> bool {
        self.try_subtract_from(other).is_some()
    }

    /// Attempt to cover `self` using `other` (assuming all symbolic vars >= 1), returning
    /// the remaining unused positive budget `other - self` on success, or `None` if `self`
    /// cannot be proved `<= other`. Rejects any negative term in `other`.
    pub fn try_subtract_from(&self, other: &SymCoeff) -> Option<SymCoeff> {
        if other.has_negative_term() {
            return None;
        }
        if self.is_zero() {
            return Some(other.clone());
        }
        if other.is_zero() {
            if self.exact_terms.values().all(|v| !v.is_pos()) {
                return Some(SymCoeff::default());
            }
            return None;
        }
        let mut remaining_other = other.exact_terms.clone();
        // Process higher-degree required monomials first so exact/tight dominators are
        // reserved for them before lower-degree terms consume them.
        let mut req_terms: Vec<(&BTreeMap<String, u32>, &ExactRat)> = self
            .exact_terms
            .iter()
            .filter(|(_, v)| v.is_pos())
            .collect();
        req_terms.sort_by(|(m1, _), (m2, _)| {
            let d1: u32 = m1.values().sum();
            let d2: u32 = m2.values().sum();
            d2.cmp(&d1).then_with(|| m1.cmp(m2))
        });

        for (sm, sv) in req_terms {
            let mut need = sv.clone();
            // 1. Consume exact monomial match first (up to available budget).
            if let Some(ov) = remaining_other.get_mut(sm) {
                if ov.is_pos() {
                    if *ov >= need {
                        *ov = ov.sub(&need);
                        need = ExactRat::zero();
                    } else {
                        need = need.sub(ov);
                        *ov = ExactRat::zero();
                    }
                }
            }
            // 2. Consume remaining need from dominating higher-degree monomials (smallest degree first).
            if need.is_pos() {
                let mut doms: Vec<BTreeMap<String, u32>> = remaining_other
                    .iter()
                    .filter(|(om, ov)| *om != sm && ov.is_pos() && mono_dominates(om, sm))
                    .map(|(om, _)| om.clone())
                    .collect();
                doms.sort_by(|m1, m2| {
                    let d1: u32 = m1.values().sum();
                    let d2: u32 = m2.values().sum();
                    d1.cmp(&d2).then_with(|| m1.cmp(m2))
                });
                for dom_key in doms {
                    if !need.is_pos() {
                        break;
                    }
                    if let Some(ov) = remaining_other.get_mut(&dom_key) {
                        if *ov >= need {
                            *ov = ov.sub(&need);
                            need = ExactRat::zero();
                        } else {
                            need = need.sub(ov);
                            *ov = ExactRat::zero();
                        }
                    }
                }
            }
            if need.is_pos() {
                return None;
            }
        }
        let mut rem = SymCoeff {
            exact_terms: remaining_other,
            terms: BTreeMap::new(),
        };
        rem.sync_f64_cache();
        Some(rem)
    }

    /// Raise a `SymCoeff` polynomial to a small non-negative integer power `exp`.
    pub fn pow_u32(&self, mut exp: u32) -> Option<Self> {
        if exp > 32 {
            return None;
        }
        let mut acc = Self::constant_exact(ExactRat::one());
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(&base);
                if acc.exact_terms.len() > 256 {
                    return None;
                }
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
                if base.exact_terms.len() > 256 {
                    return None;
                }
            }
        }
        Some(acc)
    }

    /// Exact/conservative square root of a non-negative `SymCoeff` multiplier (`RT-W1-5`).
    /// For odd variable exponents `v^(2k+1)`, emits `v^k * sqrt(v)` (exact!) instead of
    /// rounding up to `v^(k+1)`, so `sqrt(q * Adv)` is NEVER inflated to `q * sqrt(Adv)`.
    /// When `allow_upper_approx` is `false` (used on RHS claimed bounds), refuses to split
    /// multi-term sums (`sqrt(a+b) < sqrt(a)+sqrt(b)`) and only takes exact rational roots.
    pub fn sqrt_with_polarity(&self, allow_upper_approx: bool) -> Option<Self> {
        if self.has_negative_term() {
            return None;
        }
        let pos_terms: Vec<_> = self
            .exact_terms
            .iter()
            .filter(|(_, v)| v.is_pos())
            .collect();
        if !allow_upper_approx && pos_terms.len() > 1 {
            return None;
        }
        let mut out = Self::default();
        for (mono, val) in pos_terms {
            let r = if allow_upper_approx {
                val.sqrt_exact_or_upper()?
            } else {
                // On RHS (lower bound), compute exact root if perfect square, else floor rational root
                // (never inflate the claimed bound!).
                val.sqrt_exact_or_lower()?
            };
            let mut new_mono = BTreeMap::new();
            for (v, &p) in mono {
                let even = p / 2;
                if even > 0 {
                    *new_mono.entry(v.clone()).or_insert(0) += even;
                }
                if p % 2 == 1 {
                    *new_mono.entry(format!("sqrt({v})")).or_insert(0) += 1;
                }
            }
            let next = match out.exact_terms.get(&new_mono) {
                Some(existing) => existing.add(&r),
                None => r,
            };
            if !next.is_zero() {
                out.exact_terms.insert(new_mono, next);
            }
        }
        out.sync_f64_cache();
        Some(out)
    }

    pub fn sqrt_upper(&self) -> Option<Self> {
        self.sqrt_with_polarity(true)
    }

    /// True if `self` involves any symbolic variable (like `delta`, `q_H`, `U`) that `other` omits.
    pub fn has_missing_multiplier_in(&self, other: &SymCoeff) -> Option<String> {
        for (sm, sv) in &self.exact_terms {
            if !sv.is_pos() || sm.is_empty() {
                continue;
            }
            let covered = other
                .exact_terms
                .iter()
                .any(|(om, ov)| ov.is_pos() && mono_dominates(om, sm));
            if !covered {
                return Some(format_mono(sm));
            }
        }
        None
    }

    pub fn constant_exact_value(&self) -> ExactRat {
        self.exact_terms
            .get(&BTreeMap::new())
            .cloned()
            .unwrap_or_else(ExactRat::zero)
    }

    pub fn constant_value(&self) -> f64 {
        self.constant_exact_value().to_f64()
    }

    pub fn is_pure_constant(&self) -> bool {
        self.exact_terms.len() == 1 && self.exact_terms.contains_key(&BTreeMap::new())
    }

    pub fn format_inline(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut parts = Vec::new();
        for (mono, val) in &self.exact_terms {
            if val.is_zero() {
                continue;
            }
            let mstr = format_mono(mono);
            if mstr.is_empty() {
                parts.push(val.format_exact());
            } else if val.is_one() {
                parts.push(mstr);
            } else {
                parts.push(format!("{} * {}", val.format_exact(), mstr));
            }
        }
        parts.join(" + ")
    }
}

fn mono_half_powers(mono: &BTreeMap<String, u32>) -> BTreeMap<String, u64> {
    let mut hp: BTreeMap<String, u64> = BTreeMap::new();
    for (v, &p) in mono {
        if let Some(inner) = v.strip_prefix("sqrt(").and_then(|s| s.strip_suffix(')')) {
            *hp.entry(inner.to_string()).or_insert(0) += p as u64;
        } else {
            *hp.entry(v.clone()).or_insert(0) += (p as u64) * 2;
        }
    }
    hp
}

fn mono_dominates(hi: &BTreeMap<String, u32>, lo: &BTreeMap<String, u32>) -> bool {
    let hi_hp = mono_half_powers(hi);
    let lo_hp = mono_half_powers(lo);
    for (v, &p) in &lo_hp {
        if hi_hp.get(v).copied().unwrap_or(0) < p {
            return false;
        }
    }
    true
}

pub(super) fn format_mono(mono: &BTreeMap<String, u32>) -> String {
    let mut parts = Vec::new();
    for (v, &p) in mono {
        if p == 1 {
            parts.push(v.clone());
        } else if p > 1 {
            parts.push(format!("{v}^{p}"));
        }
    }
    parts.join(" * ")
}
