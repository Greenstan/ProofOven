use std::collections::BTreeMap;

use crate::types::SecurityRegime;

use super::big_nat::BigNat;
use super::eval::canonicalize_pow2_ratio_term;
use super::exact_rat::ExactRat;
use super::normalize::{parse_numer_as_poly, poly_to_coeff_and_numer};
use super::sym_coeff::{AdvKey, SymCoeff};

/// Normalized statistical / negligible bound atom.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StatTerm {
    /// Normalized `numer / 2^pow2_sym`, e.g. `(delta + q_H)^2 / 2^lambda`
    /// with any additive constant `+k` in the exponent folded into the term coefficient `2^(-k)`.
    Pow2Ratio { numer: String, pow2_sym: String },
    /// `negl(param)`
    Negl(String),
    /// Generic normalized symbolic statistical term.
    Raw(String),
}

impl StatTerm {
    pub fn format_atom(&self) -> String {
        match self {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                let needs_parens = (numer.contains(" + ") || numer.contains(" - "))
                    && !(numer.starts_with('(') && numer.ends_with(')'));
                if needs_parens {
                    format!("({numer}) / 2^{pow2_sym}")
                } else {
                    format!("{numer} / 2^{pow2_sym}")
                }
            }
            StatTerm::Negl(p) => format!("negl({p})"),
            StatTerm::Raw(r) => r.clone(),
        }
    }
}

/// Structured symbolic advantage bound expression backed by exact arbitrary-precision
/// rationals (`exact_constant`, `exact_stat_terms`, `SymCoeff::exact_terms`), with
/// `constant` and `stat_terms` kept synced as `f64` caches for `estimator.rs` display only.
#[derive(Debug, Clone, Default)]
pub struct BoundExpr {
    /// Display/estimator `f64` mirror of `exact_constant` (NEVER used for soundness checks).
    pub constant: f64,
    /// Authoritative exact rational constant term.
    pub exact_constant: ExactRat,
    pub adv_terms: BTreeMap<AdvKey, SymCoeff>,
    /// Display/estimator `f64` mirror of `exact_stat_terms` (NEVER used for soundness checks).
    pub stat_terms: BTreeMap<StatTerm, f64>,
    /// Authoritative exact rational coefficients for statistical terms.
    pub exact_stat_terms: BTreeMap<StatTerm, ExactRat>,
}

/// Alias matching Spec 14 PRF-19 terminology.
pub type BoundPoly = BoundExpr;

impl PartialEq for BoundExpr {
    fn eq(&self, other: &Self) -> bool {
        self.exact_constant == other.exact_constant
            && self.adv_terms == other.adv_terms
            && self.exact_stat_terms == other.exact_stat_terms
    }
}

impl Eq for BoundExpr {}


impl BoundExpr {
    pub(super) fn sync_f64_cache(&mut self) {
        self.constant = self.exact_constant.to_f64();
        self.exact_stat_terms.retain(|_, v| !v.is_zero());
        self.stat_terms.clear();
        for (k, v) in &self.exact_stat_terms {
            self.stat_terms.insert(k.clone(), v.to_f64());
        }
    }

    pub fn zero() -> Self {
        Self::default()
    }

    pub fn constant_exact(val: ExactRat) -> Self {
        let mut out = Self {
            exact_constant: val,
            ..Self::default()
        };
        out.sync_f64_cache();
        out
    }

    pub fn constant(val: f64) -> Self {
        Self::constant_exact(ExactRat::from_f64(val))
    }

    pub fn adv(name: impl Into<String>, coeff: SymCoeff) -> Self {
        let mut out = Self::default();
        if !coeff.is_zero() {
            out.adv_terms.insert(AdvKey::linear(name), coeff);
        }
        out
    }

    pub fn adv_sqrt(name: impl Into<String>, coeff: SymCoeff) -> Self {
        let mut out = Self::default();
        if !coeff.is_zero() {
            out.adv_terms.insert(AdvKey::sqrt(name), coeff);
        }
        out
    }

    pub(super) fn insert_stat_term(&mut self, term: StatTerm, coeff: ExactRat) {
        if coeff.is_zero() {
            return;
        }
        let (mut cur_term, mut cur_coeff) = canonicalize_pow2_ratio_term(term, coeff);
        loop {
            let Some(existing) = self.exact_stat_terms.remove(&cur_term) else {
                if !cur_coeff.is_zero() {
                    self.exact_stat_terms.insert(cur_term, cur_coeff);
                }
                break;
            };
            let merged = existing.add(&cur_coeff);
            if merged.is_zero() {
                break;
            }
            let (next_term, next_coeff) = canonicalize_pow2_ratio_term(cur_term, merged);
            cur_term = next_term;
            cur_coeff = next_coeff;
        }
        self.sync_f64_cache();
    }

    pub fn clamp_constant_to_one(&mut self) {
        let one = ExactRat::one();
        if self.exact_constant > one {
            self.exact_constant = one;
            self.sync_f64_cache();
        }
    }

    pub fn is_zero(&self) -> bool {
        self.exact_constant.is_zero()
            && self.adv_terms.values().all(SymCoeff::is_zero)
            && self.exact_stat_terms.values().all(ExactRat::is_zero)
    }

    /// True if any numeric constant, advantage term coefficient, or statistical term coefficient is negative.
    pub fn has_negative_term(&self) -> bool {
        if self.exact_constant.is_neg() {
            return true;
        }
        if self.adv_terms.values().any(SymCoeff::has_negative_term) {
            return true;
        }
        if self.exact_stat_terms.values().any(ExactRat::is_neg) {
            return true;
        }
        false
    }

    pub fn classify_regime(&self) -> SecurityRegime {
        if self.adv_terms.values().any(|c| !c.is_zero()) {
            SecurityRegime::Computational
        } else if self.exact_constant.is_pos()
            || self.exact_stat_terms.values().any(ExactRat::is_pos)
        {
            SecurityRegime::StatisticalIT
        } else {
            SecurityRegime::PerfectIT
        }
    }

    pub fn negate(&self) -> Self {
        let mut out = Self {
            exact_constant: self.exact_constant.neg(),
            ..Self::default()
        };
        let minus_one = ExactRat::from_i64(-1);
        for (k, c) in &self.adv_terms {
            out.adv_terms.insert(k.clone(), c.scale_exact(&minus_one));
        }
        for (t, v) in &self.exact_stat_terms {
            out.exact_stat_terms.insert(t.clone(), v.neg());
        }
        out.sync_f64_cache();
        out
    }

    pub fn add_assign(&mut self, other: &BoundExpr) {
        self.exact_constant = self.exact_constant.add(&other.exact_constant);
        for (k, c) in &other.adv_terms {
            self.adv_terms.entry(k.clone()).or_default().add_assign(c);
        }
        self.adv_terms.retain(|_, c| !c.is_zero());
        for (t, v) in &other.exact_stat_terms {
            self.insert_stat_term(t.clone(), v.clone());
        }
        self.sync_f64_cache();
    }

    pub fn add(&self, other: &BoundExpr) -> Self {
        let mut out = self.clone();
        out.add_assign(other);
        out
    }

    pub fn mul_by_coeff(&self, factor: &SymCoeff) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut out = Self::default();
        let const_val = factor.constant_exact_value();
        let is_pure_const = factor.is_pure_constant();

        if !self.exact_constant.is_zero() {
            if is_pure_const {
                out.exact_constant = self.exact_constant.mul(&const_val);
            } else if let Some(k) = self.exact_constant.den.exact_pow2_exp().filter(|&k| k >= 16) {
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let signed_factor = if all_neg {
                    factor.scale_exact(&ExactRat::from_i64(-1))
                } else {
                    factor.clone()
                };
                let (poly_c, n_str) = poly_to_coeff_and_numer(&signed_factor);
                let num_rat = ExactRat::from_bignat_ratio(
                    self.exact_constant.neg ^ all_neg,
                    self.exact_constant.num.clone(),
                    BigNat::one(),
                )
                .unwrap_or_else(ExactRat::zero);
                out.insert_stat_term(
                    StatTerm::Pow2Ratio {
                        numer: n_str,
                        pow2_sym: k.to_string(),
                    },
                    num_rat.mul(&poly_c),
                );
            } else {
                let raw = format!(
                    "({}) * {}",
                    factor.format_inline(),
                    self.exact_constant.format_exact()
                );
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let sign = if all_neg {
                    if self.exact_constant.is_neg() {
                        ExactRat::one()
                    } else {
                        ExactRat::from_i64(-1)
                    }
                } else if factor.has_negative_term() || self.exact_constant.is_neg() {
                    ExactRat::from_i64(-1)
                } else {
                    ExactRat::one()
                };
                out.insert_stat_term(StatTerm::Raw(raw), sign);
            }
        }
        for (k, c) in &self.adv_terms {
            let scaled = c.mul(factor);
            if !scaled.is_zero() {
                out.adv_terms.insert(k.clone(), scaled);
            }
        }
        for (t, v) in &self.exact_stat_terms {
            if is_pure_const {
                out.insert_stat_term(t.clone(), v.mul(&const_val));
            } else {
                let fac_str = if factor.exact_terms.len() > 1 {
                    format!("({})", factor.format_inline())
                } else {
                    factor.format_inline()
                };
                let all_neg = !factor.exact_terms.is_empty()
                    && factor.exact_terms.values().all(ExactRat::is_neg);
                let scaled_term = match t {
                    StatTerm::Pow2Ratio { numer, pow2_sym } => {
                        let combined = if let (Some(np), Some(p)) =
                            (parse_numer_as_poly(numer), Some(factor))
                        {
                            let prod = np.mul(p);
                            let (c_fac, n_str) = poly_to_coeff_and_numer(&prod);
                            let eff_coeff = if prod.has_negative_term() && c_fac.is_pos() {
                                c_fac.neg()
                            } else {
                                c_fac
                            };
                            out.insert_stat_term(
                                StatTerm::Pow2Ratio {
                                    numer: n_str,
                                    pow2_sym: pow2_sym.clone(),
                                },
                                v.mul(&eff_coeff),
                            );
                            continue;
                        } else {
                            let n_wrapped = if numer.contains(" + ") || numer.contains(" - ") {
                                format!("({numer})")
                            } else {
                                numer.clone()
                            };
                            format!("{fac_str} * {n_wrapped}")
                        };
                        StatTerm::Pow2Ratio {
                            numer: combined,
                            pow2_sym: pow2_sym.clone(),
                        }
                    }
                    StatTerm::Negl(p) => {
                        // W1-P2-19 + RT-W14-14: Never discard a symbolic multiplier (positive or negative)
                        // on `negl(p)` so `q * negl(lambda)` never collapses to `negl(lambda)`.
                        if all_neg && v.is_neg() {
                            out.insert_stat_term(StatTerm::Negl(p.clone()), v.neg());
                        } else {
                            let new_v = if all_neg || factor.has_negative_term() {
                                if v.is_neg() {
                                    v.clone()
                                } else {
                                    v.neg()
                                }
                            } else {
                                v.clone()
                            };
                            out.insert_stat_term(
                                StatTerm::Raw(format!("{fac_str} * negl({p})")),
                                new_v,
                            );
                        }
                        continue;
                    }
                    StatTerm::Raw(r) => {
                        let new_v = if all_neg {
                            v.neg()
                        } else if factor.has_negative_term() {
                            if v.is_neg() {
                                v.clone()
                            } else {
                                v.neg()
                            }
                        } else {
                            v.clone()
                        };
                        out.insert_stat_term(StatTerm::Raw(format!("{fac_str} * {r}")), new_v);
                        continue;
                    }
                };
                out.insert_stat_term(scaled_term, v.clone());
            }
        }
        out.sync_f64_cache();
        out
    }

    pub fn max_all(bounds: &[BoundExpr]) -> Self {
        let mut out = Self::zero();
        for b in bounds {
            if b.exact_constant > out.exact_constant {
                out.exact_constant = b.exact_constant.clone();
            }
            for (k, c) in &b.adv_terms {
                let entry = out.adv_terms.entry(k.clone()).or_default();
                *entry = entry.max_with(c);
            }
            for (t, v) in &b.exact_stat_terms {
                let entry = out
                    .exact_stat_terms
                    .entry(t.clone())
                    .or_insert_with(ExactRat::zero);
                if v > entry {
                    *entry = v.clone();
                }
            }
        }
        out.sync_f64_cache();
        out
    }

    /// Polarity-sound `max(...)` aggregation (`W1-P2-18`):
    /// - `upper == true` (LHS / summed loss): sound upper bound via `max_all` (`max(A, B) <= A + B`).
    /// - `upper == false` (RHS / claimed bound): NEVER inflates `max(A, B)` to `A + B` and NEVER
    ///   calls additive `SymCoeff::max_with`. Picks a provably dominant argument if one exists,
    ///   otherwise preserves an exact canonical opaque `StatTerm::Raw("max(...)")` so
    ///   `A + B <= max(A, B)` is ALWAYS rejected.
    pub fn max_all_with_polarity(bounds: &[BoundExpr], upper: bool) -> Self {
        if bounds.is_empty() {
            return Self::zero();
        }
        if bounds.len() == 1 {
            return bounds[0].clone();
        }
        if upper {
            return Self::max_all(bounds);
        }
        // Check whether one argument provably dominates every other argument.
        for (j, cand) in bounds.iter().enumerate() {
            if cand.has_negative_term() {
                continue;
            }
            let dominates_all = bounds
                .iter()
                .enumerate()
                .all(|(i, b)| i == j || b.check_le(cand).is_empty());
            if dominates_all {
                return cand.clone();
            }
        }
        if bounds.iter().all(BoundExpr::has_negative_term) {
            return bounds[0].clone();
        }
        // Incomparable arguments: retain non-dominated canonical representations as opaque `max(...)`.
        let mut kept: Vec<&BoundExpr> = Vec::new();
        for (i, b) in bounds.iter().enumerate() {
            let dominated = bounds.iter().enumerate().any(|(j, other)| {
                i != j
                    && !other.has_negative_term()
                    && b.check_le(other).is_empty()
                    && (!other.check_le(b).is_empty() || j < i)
            });
            if !dominated {
                kept.push(b);
            }
        }
        let mut parts: Vec<String> = if kept.is_empty() {
            bounds.iter().map(BoundExpr::format_canonical).collect()
        } else {
            kept.iter().map(|b| b.format_canonical()).collect()
        };
        parts.sort();
        parts.dedup();
        let mut out = Self::zero();
        out.insert_stat_term(
            StatTerm::Raw(format!("max({})", parts.join(", "))),
            ExactRat::one(),
        );
        out
    }

}
