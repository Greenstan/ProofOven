use super::bound_expr::{BoundExpr, StatTerm};
use super::exact_rat::ExactRat;
use super::normalize::parse_numer_as_poly;
use super::sym_coeff::AdvKey;

/// Detailed failure reason when verifying `summed <= claimed`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundMismatch {
    /// Claimed `0` (perfect security) but summed hop bound is non-zero.
    NonZeroVsZero { summed: String },
    /// Summed bound invokes an assumption absent from the claimed bound.
    DroppedAssumption { assumption: String, summed_coeff: String },
    /// Summed bound carries a stronger root exponent (e.g. `sqrt(Adv)` vs `Adv`).
    RootExponentMismatch {
        assumption: String,
        summed_exp: String,
        claimed_exp: String,
    },
    /// Hybrid/query multiplier (e.g. `delta`) is missing or undercounted in the claim.
    UndercountedMultiplier {
        assumption: String,
        missing: String,
        summed_coeff: String,
        claimed_coeff: String,
    },
    /// Numeric coefficient in summed bound exceeds claimed coefficient.
    CoefficientExceeded {
        term: String,
        summed_coeff: String,
        claimed_coeff: String,
    },
    /// Statistical or negligible term missing or exceeded in the claim.
    MissingStatTerm { term: String, coeff: String },
    /// Constant statistical loss exceeds claimed constant.
    ConstantExceeded { summed: ExactRat, claimed: ExactRat },
}

impl BoundMismatch {
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            BoundMismatch::NonZeroVsZero { .. } => "E_REDUCTION_FALSIFIED",
            BoundMismatch::DroppedAssumption { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::RootExponentMismatch { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::UndercountedMultiplier { .. } => "E_LEAN_COST_MISMATCH",
            BoundMismatch::CoefficientExceeded { .. } => "E_LEAN_COST_MISMATCH",
            BoundMismatch::MissingStatTerm { .. } => "E_LEAN_BOUND_MISMATCH",
            BoundMismatch::ConstantExceeded { .. } => "E_REDUCTION_FALSIFIED",
        }
    }

    pub fn message(&self) -> String {
        match self {
            BoundMismatch::NonZeroVsZero { summed } => {
                format!("claimed zero advantage bound (0), but proof hops accumulate non-zero loss '{summed}'")
            }
            BoundMismatch::DroppedAssumption { assumption, summed_coeff } => {
                format!("dropped assumption term '{summed_coeff} * Adv({assumption})' is missing from claimed bound")
            }
            BoundMismatch::RootExponentMismatch {
                assumption,
                summed_exp,
                claimed_exp,
            } => {
                format!("root exponent mismatch on Adv({assumption}): hops require exponent {summed_exp} (>= claimed exponent {claimed_exp})")
            }
            BoundMismatch::UndercountedMultiplier {
                assumption,
                missing,
                summed_coeff,
                claimed_coeff,
            } => {
                format!("undercounted hybrid/query multiplier '{missing}' on Adv({assumption}): summed '{summed_coeff}' exceeds claimed '{claimed_coeff}'")
            }
            BoundMismatch::CoefficientExceeded {
                term,
                summed_coeff,
                claimed_coeff,
            } => {
                format!("bound coefficient exceeded on '{term}': summed '{summed_coeff}' > claimed '{claimed_coeff}'")
            }
            BoundMismatch::MissingStatTerm { term, coeff } => {
                format!("statistical term '{coeff} * {term}' is missing or exceeds claimed bound")
            }
            BoundMismatch::ConstantExceeded { summed, claimed } => {
                format!(
                    "constant advantage loss {} exceeds claimed constant {}",
                    summed.format_exact(),
                    claimed.format_exact()
                )
            }
        }
    }
}

impl BoundExpr {
    /// Exact rational & symbolic check `self <= claimed`, returning all detected violations.
    /// Zero `f64` epsilon tolerance: `1 / 2^256 <= 0` ALWAYS fails!
    pub fn check_le(&self, claimed: &BoundExpr) -> Vec<BoundMismatch> {
        let mut errs = Vec::new();
        // Always reject any negative term in the claimed bound (`DEEP-LAT-05`),
        // whether `self` is zero or non-zero.
        if claimed.has_negative_term() {
            errs.push(BoundMismatch::ConstantExceeded {
                summed: self.exact_constant.clone(),
                claimed: claimed.exact_constant.clone(),
            });
            return errs;
        }
        // Reject invalid arithmetic sentinels in either bound (`AUD-PRV-9`).
        for st in self.exact_stat_terms.keys().chain(claimed.exact_stat_terms.keys()) {
            if let StatTerm::Raw(r) = st {
                if r.starts_with("invalid_") {
                    errs.push(BoundMismatch::MissingStatTerm {
                        term: r.clone(),
                        coeff: "1".to_string(),
                    });
                    return errs;
                }
            }
        }
        if self.is_zero() {
            return errs;
        }
        if claimed.is_zero() {
            if !self.has_negative_term()
                || self.exact_constant.is_pos()
                || self.adv_terms.values().any(|c| !c.is_zero())
                || self.exact_stat_terms.values().any(ExactRat::is_pos)
            {
                errs.push(BoundMismatch::NonZeroVsZero {
                    summed: self.format_canonical(),
                });
            }
            return errs;
        }

        // 1. Constant term check (100% exact rational comparison!)
        if self.exact_constant > claimed.exact_constant {
            errs.push(BoundMismatch::ConstantExceeded {
                summed: self.exact_constant.clone(),
                claimed: claimed.exact_constant.clone(),
            });
        }

        // 2. Assumption terms check — consume matched positive budget so one claimed
        // term can NEVER be reused to discharge multiple obligations (`AUD-PRV-01`).
        let mut rem_adv = claimed.adv_terms.clone();
        for (sk, sc) in &self.adv_terms {
            if sc.is_zero() {
                continue;
            }
            let matching_keys: Vec<AdvKey> = rem_adv
                .keys()
                .filter(|ck| sk.matches_claim(ck))
                .cloned()
                .collect();

            if matching_keys.is_empty() {
                errs.push(BoundMismatch::DroppedAssumption {
                    assumption: sk.name.clone(),
                    summed_coeff: sc.format_inline(),
                });
                continue;
            }

            // Since Adv in [0,1], smaller exponent means larger upper bound: Adv^(1/2) >= Adv^1.
            let eligible_keys: Vec<AdvKey> = matching_keys
                .iter()
                .filter(|ck| ck.root_exponent_le(sk))
                .cloned()
                .collect();
            if eligible_keys.is_empty() {
                let ck = &matching_keys[0];
                errs.push(BoundMismatch::RootExponentMismatch {
                    assumption: sk.name.clone(),
                    summed_exp: format!("{}/{}", sk.exp_num, sk.exp_den),
                    claimed_exp: format!("{}/{}", ck.exp_num, ck.exp_den),
                });
                continue;
            }

            // Try to discharge `sc` from one matching claimed key (consuming its budget).
            let mut discharged = false;
            for ck in &eligible_keys {
                if let Some(cc) = rem_adv.get(ck) {
                    if let Some(leftover) = sc.try_subtract_from(cc) {
                        rem_adv.insert(ck.clone(), leftover);
                        discharged = true;
                        break;
                    }
                }
            }
            if !discharged {
                let best_cc = rem_adv
                    .get(&eligible_keys[0])
                    .cloned()
                    .unwrap_or_default();
                if let Some(missing) = sc.has_missing_multiplier_in(&best_cc) {
                    errs.push(BoundMismatch::UndercountedMultiplier {
                        assumption: sk.name.clone(),
                        missing,
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: best_cc.format_inline(),
                    });
                } else {
                    errs.push(BoundMismatch::CoefficientExceeded {
                        term: format!("Adv({})", sk.name),
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: best_cc.format_inline(),
                    });
                }
            }
        }

        // 3. Statistical terms check (100% exact rational + polynomial multiset comparison,
        // consuming matched positive budget from `rem_stat`).
        let mut rem_stat = claimed.exact_stat_terms.clone();
        for (st, sv) in &self.exact_stat_terms {
            if !sv.is_pos() {
                continue;
            }
            let covered = match st {
                StatTerm::Pow2Ratio { numer, pow2_sym } => {
                    // 3a. Exact key match (consume if sufficient).
                    let exact_ok = if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if exact_ok {
                        true
                    } else {
                        // 3b. `negl(p)` covers ONLY symbolic `2^p` with polynomial numerator
                        // (NEVER fixed concrete `2^20` and NEVER `2^lambda / 2^lambda`, `AUD-PRV-3`, `AUD-BOUND-01`).
                        let sym_denom = !pow2_sym.is_empty()
                            && !pow2_sym.chars().all(|c| c.is_ascii_digit());
                        let poly_numer = is_polynomial_numer(numer);
                        let negl_suffix = format!(" * negl({pow2_sym})");
                        let negl_covers = sym_denom
                            && poly_numer
                            && claimed.exact_stat_terms.iter().any(|(ct, cv)| {
                                cv.is_pos()
                                    && match ct {
                                        StatTerm::Negl(p) => p == pow2_sym,
                                        StatTerm::Raw(r) => r
                                            .strip_suffix(&negl_suffix)
                                            .and_then(|pre| parse_numer_as_poly(pre.trim()))
                                            .is_some_and(|p| !p.has_negative_term()),
                                        _ => false,
                                    }
                            });
                        if negl_covers {
                            true
                        } else {
                            // 3c. Dominating Pow2Ratio in `rem_stat` (same symbolic exponent,
                            // OR concrete `s_bits >= c_bits` such as `q_V/2^128 <= q_V/2^64` `AUD-PRV-8`).
                            let mut matched_dom: Option<(StatTerm, ExactRat)> = None;
                            let s_bits = pow2_sym.parse::<u32>().ok();
                            for (ct, cv) in &rem_stat {
                                if !cv.is_pos() {
                                    continue;
                                }
                                let StatTerm::Pow2Ratio {
                                    numer: cn,
                                    pow2_sym: cp,
                                } = ct
                                else {
                                    continue;
                                };
                                let eff_sv = if cp == pow2_sym {
                                    sv.clone()
                                } else if let (Some(sb), Some(cb)) =
                                    (s_bits, cp.parse::<u32>().ok())
                                {
                                    if sb >= cb {
                                        let diff = i32::try_from(sb - cb).unwrap_or(i32::MAX);
                                        if diff <= 16_384 {
                                            sv.mul(&ExactRat::pow2_i32(-diff))
                                        } else {
                                            continue;
                                        }
                                    } else {
                                        continue;
                                    }
                                } else {
                                    continue;
                                };
                                if let Some(used_cv) =
                                    numer_poly_consume(&eff_sv, numer, cv, cn)
                                {
                                    matched_dom = Some((ct.clone(), used_cv));
                                    break;
                                }
                            }
                            if let Some((ct_key, used)) = matched_dom {
                                if let Some(cv) = rem_stat.get_mut(&ct_key) {
                                    *cv = cv.sub(&used);
                                }
                                true
                            } else if let Some(cv) = claimed.exact_stat_terms.get(st) {
                                errs.push(BoundMismatch::CoefficientExceeded {
                                    term: st.format_atom(),
                                    summed_coeff: sv.format_exact(),
                                    claimed_coeff: cv.format_exact(),
                                });
                                true
                            } else {
                                false
                            }
                        }
                    }
                }
                StatTerm::Negl(p) => {
                    // RT-W14-14: Compare exact coefficients and deduct from `rem_stat` uniformly.
                    if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: format!("negl({p})"),
                                summed_coeff: sv.format_exact(),
                                claimed_coeff: cv.format_exact(),
                            });
                            true
                        }
                    } else {
                        false
                    }
                }
                StatTerm::Raw(r) => {
                    if let Some(cv) = rem_stat.get_mut(st) {
                        if *sv <= *cv {
                            *cv = cv.sub(sv);
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: r.clone(),
                                summed_coeff: sv.format_exact(),
                                claimed_coeff: cv.format_exact(),
                            });
                            true
                        }
                    } else {
                        false
                    }
                }
            };
            if !covered {
                errs.push(BoundMismatch::MissingStatTerm {
                    term: st.format_atom(),
                    coeff: sv.format_exact(),
                });
            }
        }

        errs
    }
}

fn is_polynomial_numer(s: &str) -> bool {
    parse_numer_as_poly(s).is_some()
}

/// Check whether `sv * small <= cv * big` using exact polynomial comparison (multiset/coefficient
/// aware), returning the fraction of `cv` consumed on success (`AUD-PRV-01`, `AUD-PRV-47`, `AUD-PRV-48`).
fn numer_poly_consume(sv: &ExactRat, small: &str, cv: &ExactRat, big: &str) -> Option<ExactRat> {
    if small == big {
        return (*sv <= *cv).then_some(sv.clone());
    }
    if let (Some(sp), Some(bp)) = (parse_numer_as_poly(small), parse_numer_as_poly(big)) {
        let lhs_poly = sp.scale_exact(sv);
        let rhs_poly = bp.scale_exact(cv);
        if lhs_poly.is_le(&rhs_poly) {
            // Compute the tightest fraction of `cv` needed (at most `cv`):
            // if `sv <= cv` and `sp <= bp`, consuming `sv` leaves `cv - sv`; else consume full `cv`.
            if *sv <= *cv && sp.is_le(&bp) {
                return Some(sv.clone());
            }
            return Some(cv.clone());
        }
        return None;
    }
    None
}
