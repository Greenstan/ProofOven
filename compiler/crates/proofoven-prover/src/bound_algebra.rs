use std::collections::BTreeMap;
use std::fmt;

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use crate::types::SecurityRegime;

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

    pub fn matches_claim(&self, claim: &AdvKey) -> bool {
        if self.name.eq_ignore_ascii_case(&claim.name) {
            return true;
        }
        // Allow `Adv(DDH)` to match `Adv(DDH(G))` or vice-versa when base names match
        // and one omits type/group parameters.
        let s_has_paren = self.name.contains('(');
        let c_has_paren = claim.name.contains('(');
        if s_has_paren != c_has_paren
            && self.base_name().eq_ignore_ascii_case(claim.base_name())
        {
            return true;
        }
        false
    }
}

/// Symbolic multiplier polynomial `sum_i coeff_i * prod_j var_j^(pow_j)`.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct SymCoeff {
    /// Key is a sorted map of `(var_name -> exponent)`. Empty map means constant factor.
    pub terms: BTreeMap<BTreeMap<String, u32>, f64>,
}

impl SymCoeff {
    pub fn constant(val: f64) -> Self {
        let mut s = Self::default();
        if val.abs() > 1e-12 {
            s.terms.insert(BTreeMap::new(), val);
        }
        s
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut mono = BTreeMap::new();
        mono.insert(name.into(), 1);
        let mut s = Self::default();
        s.terms.insert(mono, 1.0);
        s
    }

    pub fn is_zero(&self) -> bool {
        self.terms.values().all(|v| v.abs() <= 1e-12)
    }

    pub fn is_constant_one(&self) -> bool {
        self.terms.len() == 1
            && self
                .terms
                .get(&BTreeMap::new())
                .is_some_and(|v| (*v - 1.0).abs() <= 1e-9)
    }

    pub fn add_assign(&mut self, other: &SymCoeff) {
        for (mono, &val) in &other.terms {
            let entry = self.terms.entry(mono.clone()).or_insert(0.0);
            *entry += val;
            if entry.abs() <= 1e-12 {
                self.terms.remove(mono);
            }
        }
    }

    pub fn scale(&self, factor: f64) -> Self {
        if factor.abs() <= 1e-12 {
            return Self::default();
        }
        let mut out = Self::default();
        for (mono, &val) in &self.terms {
            let v = val * factor;
            if v.abs() > 1e-12 {
                out.terms.insert(mono.clone(), v);
            }
        }
        out
    }

    pub fn mul(&self, other: &SymCoeff) -> Self {
        let mut out = Self::default();
        for (m1, &v1) in &self.terms {
            for (m2, &v2) in &other.terms {
                let mut m = m1.clone();
                for (var, &pow) in m2 {
                    *m.entry(var.clone()).or_insert(0) += pow;
                }
                let entry = out.terms.entry(m).or_insert(0.0);
                *entry += v1 * v2;
            }
        }
        out.terms.retain(|_, v| v.abs() > 1e-12);
        out
    }

    pub fn max_with(&self, other: &SymCoeff) -> Self {
        let mut out = self.clone();
        for (mono, &oval) in &other.terms {
            match out.terms.get_mut(mono) {
                Some(sval) => {
                    if oval > *sval {
                        *sval = oval;
                    }
                }
                None => {
                    // Check if an existing monomial already strictly dominates `mono` (or vice-versa).
                    if self.single_mono_dominated_by(mono, oval) {
                        out.terms.retain(|m, _| !mono_dominates(mono, m) || m == mono);
                        out.terms.insert(mono.clone(), oval);
                    } else if !self.terms.iter().any(|(m, &v)| mono_dominates(m, mono) && v + 1e-9 >= oval) {
                        out.terms.insert(mono.clone(), oval);
                    }
                }
            }
        }
        out
    }

    fn single_mono_dominated_by(&self, dom: &BTreeMap<String, u32>, dom_val: f64) -> bool {
        self.terms
            .iter()
            .any(|(m, &v)| m != dom && mono_dominates(dom, m) && dom_val + 1e-9 >= v)
    }

    /// Check `self <= other` under the standard assumption that positive symbolic
    /// parameters (`delta`, `q_H`, `q`, `n`, `U`, ...) satisfy `var >= 1`.
    pub fn is_le(&self, other: &SymCoeff) -> bool {
        if self.is_zero() {
            return true;
        }
        if other.is_zero() {
            return false;
        }
        // Fast path: exact monomial-by-monomial check.
        let mut remaining_other = other.terms.clone();
        for (sm, &sv) in &self.terms {
            if sv <= 0.0 {
                continue;
            }
            if let Some(ov) = remaining_other.get_mut(sm) {
                if *ov + 1e-9 >= sv {
                    *ov -= sv;
                    continue;
                }
                return false;
            }
            // Allow `sm` to be dominated by a strictly larger monomial in `other`
            // (e.g., `1 <= delta`, `delta <= delta^2`, `1 <= q_H`).
            let dominator = remaining_other
                .iter()
                .find(|(om, ov)| **ov + 1e-9 >= sv && mono_dominates(om, sm))
                .map(|(om, _)| om.clone());
            if let Some(dom_key) = dominator {
                if let Some(ov) = remaining_other.get_mut(&dom_key) {
                    *ov -= sv;
                }
            } else {
                return false;
            }
        }
        true
    }

    /// True if `self` involves any symbolic variable (like `delta`, `q_H`, `U`) that `other` omits.
    pub fn has_missing_multiplier_in(&self, other: &SymCoeff) -> Option<String> {
        for (sm, &sv) in &self.terms {
            if sv <= 1e-12 || sm.is_empty() {
                continue;
            }
            let covered = other
                .terms
                .iter()
                .any(|(om, &ov)| ov > 1e-12 && mono_dominates(om, sm));
            if !covered {
                return Some(format_mono(sm));
            }
        }
        None
    }

    pub fn constant_value(&self) -> f64 {
        self.terms.get(&BTreeMap::new()).copied().unwrap_or(0.0)
    }

    pub fn format_inline(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut parts = Vec::new();
        for (mono, &val) in &self.terms {
            if val.abs() <= 1e-12 {
                continue;
            }
            let mstr = format_mono(mono);
            if mstr.is_empty() {
                parts.push(format_scalar(val));
            } else if (val - 1.0).abs() <= 1e-9 {
                parts.push(mstr);
            } else {
                parts.push(format!("{} * {}", format_scalar(val), mstr));
            }
        }
        parts.join(" + ")
    }
}

fn mono_dominates(hi: &BTreeMap<String, u32>, lo: &BTreeMap<String, u32>) -> bool {
    for (v, &p) in lo {
        if hi.get(v).copied().unwrap_or(0) < p {
            return false;
        }
    }
    true
}

fn format_mono(mono: &BTreeMap<String, u32>) -> String {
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

fn format_scalar(v: f64) -> String {
    if (v - v.round()).abs() <= 1e-9 {
        return format!("{}", v.round() as i64);
    }
    // Render clean dyadic/small fractions like 1/2, 1/4, 3/4, 1/8.
    for den in [2, 3, 4, 5, 6, 8, 16] {
        let num = v * den as f64;
        if (num - num.round()).abs() <= 1e-9 {
            return format!("{}/{}", num.round() as i64, den);
        }
    }
    format!("{v:.4}")
}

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
                format!("{numer} / 2^{pow2_sym}")
            }
            StatTerm::Negl(p) => format!("negl({p})"),
            StatTerm::Raw(r) => r.clone(),
        }
    }
}

/// Structured symbolic advantage bound expression.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct BoundExpr {
    pub constant: f64,
    pub adv_terms: BTreeMap<AdvKey, SymCoeff>,
    pub stat_terms: BTreeMap<StatTerm, f64>,
}

/// Detailed failure reason when verifying `summed <= claimed`.
#[derive(Debug, Clone, PartialEq)]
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
    ConstantExceeded { summed: f64, claimed: f64 },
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
                format!("constant advantage loss {} exceeds claimed constant {}", format_scalar(*summed), format_scalar(*claimed))
            }
        }
    }
}

impl BoundExpr {
    pub fn zero() -> Self {
        Self::default()
    }

    pub fn constant(val: f64) -> Self {
        Self {
            constant: val,
            ..Self::default()
        }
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

    pub fn is_zero(&self) -> bool {
        self.constant.abs() <= 1e-12
            && self.adv_terms.values().all(SymCoeff::is_zero)
            && self.stat_terms.values().all(|v| v.abs() <= 1e-12)
    }

    /// True if any numeric constant, advantage term coefficient, or statistical term coefficient is negative.
    pub fn has_negative_term(&self) -> bool {
        if self.constant < -1e-12 {
            return true;
        }
        if self
            .adv_terms
            .values()
            .any(|c| c.terms.values().any(|&v| v < -1e-12))
        {
            return true;
        }
        if self.stat_terms.values().any(|&v| v < -1e-12) {
            return true;
        }
        false
    }

    pub fn classify_regime(&self) -> SecurityRegime {
        if self.adv_terms.values().any(|c| !c.is_zero()) {
            SecurityRegime::Computational
        } else if self.constant > 1e-12 || self.stat_terms.values().any(|v| *v > 1e-12) {
            SecurityRegime::StatisticalIT
        } else {
            SecurityRegime::PerfectIT
        }
    }

    pub fn add_assign(&mut self, other: &BoundExpr) {
        self.constant += other.constant;
        for (k, c) in &other.adv_terms {
            self.adv_terms.entry(k.clone()).or_default().add_assign(c);
        }
        self.adv_terms.retain(|_, c| !c.is_zero());
        for (t, &v) in &other.stat_terms {
            let entry = self.stat_terms.entry(t.clone()).or_insert(0.0);
            *entry += v;
            if entry.abs() <= 1e-12 {
                self.stat_terms.remove(t);
            }
        }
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
        let const_val = factor.constant_value();
        if self.constant.abs() > 1e-12 {
            if (factor.terms.len() == 1) && factor.terms.contains_key(&BTreeMap::new()) {
                out.constant = self.constant * const_val;
            } else {
                let raw = format!("({}) * {}", factor.format_inline(), format_scalar(self.constant));
                *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            }
        }
        for (k, c) in &self.adv_terms {
            let scaled = c.mul(factor);
            if !scaled.is_zero() {
                out.adv_terms.insert(k.clone(), scaled);
            }
        }
        for (t, &v) in &self.stat_terms {
            if factor.terms.len() == 1 && factor.terms.contains_key(&BTreeMap::new()) {
                *out.stat_terms.entry(t.clone()).or_insert(0.0) += v * const_val;
            } else {
                let scaled_term = match t {
                    StatTerm::Pow2Ratio { numer, pow2_sym } => StatTerm::Pow2Ratio {
                        numer: format!("{} * {}", factor.format_inline(), numer),
                        pow2_sym: pow2_sym.clone(),
                    },
                    StatTerm::Negl(p) => StatTerm::Negl(p.clone()),
                    StatTerm::Raw(r) => StatTerm::Raw(format!("{} * {r}", factor.format_inline())),
                };
                *out.stat_terms.entry(scaled_term).or_insert(0.0) += v;
            }
        }
        out
    }

    pub fn max_all(bounds: &[BoundExpr]) -> Self {
        let mut out = Self::zero();
        for b in bounds {
            if b.constant > out.constant {
                out.constant = b.constant;
            }
            for (k, c) in &b.adv_terms {
                let entry = out.adv_terms.entry(k.clone()).or_default();
                *entry = entry.max_with(c);
            }
            for (t, &v) in &b.stat_terms {
                let entry = out.stat_terms.entry(t.clone()).or_insert(0.0);
                if v > *entry {
                    *entry = v;
                }
            }
        }
        out
    }

    /// Check `self <= claimed`, returning all detected bound algebra violations.
    pub fn check_le(&self, claimed: &BoundExpr) -> Vec<BoundMismatch> {
        let mut errs = Vec::new();
        if self.is_zero() {
            return errs;
        }
        if claimed.is_zero() {
            errs.push(BoundMismatch::NonZeroVsZero {
                summed: self.format_canonical(),
            });
            return errs;
        }

        // 1. Constant term check
        if self.constant > claimed.constant + 1e-12 {
            // A negligible term in claim does NOT cover a positive constant like 1/4.
            errs.push(BoundMismatch::ConstantExceeded {
                summed: self.constant,
                claimed: claimed.constant,
            });
        }

        // 2. Assumption terms check
        for (sk, sc) in &self.adv_terms {
            if sc.is_zero() {
                continue;
            }
            // Find exact or base-name matching claim term.
            let matched = claimed
                .adv_terms
                .iter()
                .filter(|(ck, _)| sk.matches_claim(ck))
                .collect::<Vec<_>>();

            if matched.is_empty() {
                errs.push(BoundMismatch::DroppedAssumption {
                    assumption: sk.name.clone(),
                    summed_coeff: sc.format_inline(),
                });
                continue;
            }

            // Pick best match with matching or smaller root exponent (since Adv in [0,1],
            // smaller exponent means larger upper bound: Adv^(1/2) >= Adv^1).
            let best = matched
                .iter()
                .find(|(ck, _)| ck.root_exponent() <= sk.root_exponent() + 1e-9);
            let Some((ck, cc)) = best else {
                let (ck, _) = matched[0];
                errs.push(BoundMismatch::RootExponentMismatch {
                    assumption: sk.name.clone(),
                    summed_exp: format!("{}/{}", sk.exp_num, sk.exp_den),
                    claimed_exp: format!("{}/{}", ck.exp_num, ck.exp_den),
                });
                continue;
            };
            let _ = ck;

            if !sc.is_le(cc) {
                if let Some(missing) = sc.has_missing_multiplier_in(cc) {
                    errs.push(BoundMismatch::UndercountedMultiplier {
                        assumption: sk.name.clone(),
                        missing,
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: cc.format_inline(),
                    });
                } else {
                    errs.push(BoundMismatch::CoefficientExceeded {
                        term: format!("Adv({})", sk.name),
                        summed_coeff: sc.format_inline(),
                        claimed_coeff: cc.format_inline(),
                    });
                }
            }
        }

        // 3. Statistical terms check
        for (st, &sv) in &self.stat_terms {
            if sv <= 1e-12 {
                continue;
            }
            let covered = match st {
                StatTerm::Pow2Ratio { numer, pow2_sym } => {
                    if let Some(&cv) = claimed.stat_terms.get(st) {
                        if sv <= cv + 1e-9 {
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: st.format_atom(),
                                summed_coeff: format_scalar(sv),
                                claimed_coeff: format_scalar(cv),
                            });
                            true
                        }
                    } else {
                        // Check `negl(lambda)` dominance or dominating numerator in claim.
                        let negl_covers = claimed.stat_terms.keys().any(|ct| match ct {
                            StatTerm::Negl(p) => p == pow2_sym || p == "lambda",
                            _ => false,
                        });
                        let ratio_covers = claimed.stat_terms.iter().any(|(ct, &cv)| match ct {
                            StatTerm::Pow2Ratio {
                                numer: cn,
                                pow2_sym: cp,
                            } => {
                                cp == pow2_sym
                                    && sv <= cv + 1e-9
                                    && numer_dominated_by(numer, cn)
                            }
                            _ => false,
                        });
                        negl_covers || ratio_covers
                    }
                }
                StatTerm::Negl(p) => claimed.stat_terms.keys().any(|ct| match ct {
                    StatTerm::Negl(cp) => cp == p,
                    _ => false,
                }),
                StatTerm::Raw(r) => {
                    if let Some(&cv) = claimed.stat_terms.get(st) {
                        if sv <= cv + 1e-9 {
                            true
                        } else {
                            errs.push(BoundMismatch::CoefficientExceeded {
                                term: r.clone(),
                                summed_coeff: format_scalar(sv),
                                claimed_coeff: format_scalar(cv),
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
                    coeff: format_scalar(sv),
                });
            }
        }

        errs
    }

    pub fn format_canonical(&self) -> String {
        let mut parts = Vec::new();
        for (k, c) in &self.adv_terms {
            if c.is_zero() {
                continue;
            }
            let adv_str = if k.exp_num == 1 && k.exp_den == 1 {
                format!("Adv({})", k.name)
            } else if k.exp_num == 1 && k.exp_den == 2 {
                format!("sqrt(Adv({}))", k.name)
            } else {
                format!("Adv({})^{{{}/{}}}", k.name, k.exp_num, k.exp_den)
            };
            if c.is_constant_one() {
                parts.push(adv_str);
            } else {
                parts.push(format!("{} * {adv_str}", c.format_inline()));
            }
        }
        for (t, &v) in &self.stat_terms {
            if v <= 1e-12 {
                continue;
            }
            let atom = t.format_atom();
            if (v - 1.0).abs() <= 1e-9 {
                parts.push(atom);
            } else {
                parts.push(format!("{} * {atom}", format_scalar(v)));
            }
        }
        if self.constant.abs() > 1e-12 || parts.is_empty() {
            parts.push(format_scalar(self.constant));
        }
        parts.join(" + ")
    }
}

impl fmt::Display for BoundExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_canonical())
    }
}

/// Parse a `BoundExpr` directly from a `proofoven_syntax::Expr`.
pub fn parse_bound_ast(expr: &Expr) -> BoundExpr {
    // Handle lemma inequalities like `Pr[...] <= RHS` by extracting RHS.
    if let Expr::Binary { op: BinOp::Le, rhs, .. } = expr {
        return parse_bound_ast(&rhs.node);
    }

    match expr {
        Expr::Int(n) => BoundExpr::constant(*n as f64),
        Expr::BigInt(s) => BoundExpr::constant(s.parse::<f64>().unwrap_or(0.0)),
        Expr::Float(x) => BoundExpr::constant(*x),
        Expr::Unary { op: UnaryOp::Neg, expr: inner } => {
            let mut b = parse_bound_ast(&inner.node);
            b.constant = -b.constant;
            for coeff in b.adv_terms.values_mut() {
                *coeff = coeff.scale(-1.0);
            }
            for val in b.stat_terms.values_mut() {
                *val = -*val;
            }
            b
        }
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            parse_bound_ast(&lhs.node).add(&parse_bound_ast(&rhs.node))
        }
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => {
            let lb = parse_bound_ast(&lhs.node);
            let rb = parse_bound_ast(&rhs.node);
            if let Some(c) = expr_as_sym_coeff(&lhs.node) {
                return rb.mul_by_coeff(&c);
            }
            if let Some(c) = expr_as_sym_coeff(&rhs.node) {
                return lb.mul_by_coeff(&c);
            }
            let raw = format!("({}) * ({})", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node));
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            out
        }
        Expr::Binary { op: BinOp::Div, lhs, rhs } => {
            // Ratio over `2^(sym + offset)` or `2^k` (k >= 16), e.g. `(q_H + delta)^2 / 2^(lambda + 1)`, `q^2 / 2^256`
            if let Some((pow2_sym, pow2_offset)) = parse_pow2_expr(&rhs.node) {
                let (ncoeff, numer) = normalize_numer_expr(&lhs.node);
                let coeff = ncoeff * 2.0_f64.powi(-pow2_offset);
                let mut out = BoundExpr::zero();
                *out.stat_terms
                    .entry(StatTerm::Pow2Ratio { numer, pow2_sym })
                    .or_insert(0.0) += coeff;
                return out;
            }
            // Pure rational constant like `1/4` or `1/2`
            if let (Some(n), Some(d)) = (eval_const(&lhs.node), eval_const(&rhs.node)) {
                if d.abs() > 1e-12 {
                    return BoundExpr::constant(n / d);
                }
            }
            // Fallback division by constant
            if let Some(d) = eval_const(&rhs.node) {
                if d.abs() > 1e-12 {
                    return parse_bound_ast(&lhs.node).mul_by_coeff(&SymCoeff::constant(1.0 / d));
                }
            }
            let raw = format!("{} / {}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node));
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            out
        }
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => {
            // `Adv(X)^(1/2)`
            if let Some(exp_f) = eval_const(&rhs.node) {
                if (exp_f - 0.5).abs() <= 1e-6 {
                    let inner = parse_bound_ast(&lhs.node);
                    let mut out = BoundExpr::zero();
                    for (k, c) in inner.adv_terms {
                        out.adv_terms.insert(
                            AdvKey {
                                name: k.name,
                                exp_num: 1,
                                exp_den: 2,
                            },
                            c,
                        );
                    }
                    if !out.adv_terms.is_empty() {
                        return out;
                    }
                }
            }
            if let (Some(base), Some(exp)) = (eval_const(&lhs.node), eval_const(&rhs.node)) {
                return BoundExpr::constant(base.powf(exp));
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            out
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.eq_ignore_ascii_case("Adv") {
                let inner = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "Unknown".to_string());
                return BoundExpr::adv(inner, SymCoeff::constant(1.0));
            }
            if cname.eq_ignore_ascii_case("sqrt") {
                if let Some(a0) = args.first() {
                    let inner = parse_bound_ast(&a0.value.node);
                    if !inner.adv_terms.is_empty() {
                        let mut out = BoundExpr::zero();
                        for (k, c) in inner.adv_terms {
                            out.adv_terms.insert(
                                AdvKey {
                                    name: k.name,
                                    exp_num: k.exp_num,
                                    exp_den: k.exp_den * 2,
                                },
                                c,
                            );
                        }
                        return out;
                    }
                    if inner.constant > 0.0 {
                        return BoundExpr::constant(inner.constant.sqrt());
                    }
                }
            }
            if cname.eq_ignore_ascii_case("negl") {
                let p = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "lambda".to_string());
                let mut out = BoundExpr::zero();
                *out.stat_terms.entry(StatTerm::Negl(p)).or_insert(0.0) += 1.0;
                return out;
            }
            if cname.eq_ignore_ascii_case("max") {
                let sub: Vec<BoundExpr> = args.iter().map(|a| parse_bound_ast(&a.value.node)).collect();
                return BoundExpr::max_all(&sub);
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            out
        }
        Expr::Ident(id) => {
            if id == "0" {
                return BoundExpr::zero();
            }
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(id.clone())).or_insert(0.0) += 1.0;
            out
        }
        _ => {
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            *out.stat_terms.entry(StatTerm::Raw(raw)).or_insert(0.0) += 1.0;
            out
        }
    }
}

/// Parse a `BoundExpr` from a textual formula such as
/// `"delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda"`.
pub fn parse_bound_str(input: &str) -> BoundExpr {
    let trimmed = input.trim();
    if trimmed.is_empty() || trimmed == "0" {
        return BoundExpr::zero();
    }
    // Strip `Pr[...] <= ` prefix if present.
    let rhs = if let Some(idx) = trimmed.find("<=") {
        trimmed[idx + 2..].trim()
    } else {
        trimmed
    };
    if let Ok(spanned) = proofoven_syntax::parse_expr(rhs) {
        return parse_bound_ast(&spanned.node);
    }
    // Fallback: split on top-level '+' and parse atoms.
    let mut out = BoundExpr::zero();
    for term in split_top_level_plus(rhs) {
        let t = term.trim();
        if t.is_empty() || t == "0" {
            continue;
        }
        if let Ok(v) = t.parse::<f64>() {
            out.constant += v;
        } else if let Some((n, d)) = t.split_once('/') {
            if let (Ok(nv), Ok(dv)) = (n.trim().parse::<f64>(), d.trim().parse::<f64>()) {
                if dv.abs() > 1e-12 {
                    out.constant += nv / dv;
                    continue;
                }
            }
            *out.stat_terms.entry(StatTerm::Raw(t.to_string())).or_insert(0.0) += 1.0;
        } else {
            *out.stat_terms.entry(StatTerm::Raw(t.to_string())).or_insert(0.0) += 1.0;
        }
    }
    out
}

/// Extract a symbolic multiplier coefficient from a range expression like `1..=delta`,
/// `0..delta`, `1..=4`, or `0..q_H`.
pub fn extract_hybrid_multiplier(range_expr: &Expr) -> SymCoeff {
    match range_expr {
        Expr::Range { start, end, inclusive } => {
            if let (Some(s), Some(e)) = (eval_const(&start.node), eval_const(&end.node)) {
                let count = if *inclusive { e - s + 1.0 } else { e - s };
                return SymCoeff::constant(count.max(1.0));
            }
            // Symbolic upper bound, e.g. `1..=delta` or `0..delta`
            if let Some(c) = expr_as_sym_coeff(&end.node) {
                return c;
            }
            SymCoeff::var(format_expr_compact(&end.node))
        }
        _ => expr_as_sym_coeff(range_expr).unwrap_or_else(|| SymCoeff::var(format_expr_compact(range_expr))),
    }
}

/// Format an AST expression compactly (used across `prover.rs` and `bound_algebra.rs`).
pub fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(x) => format_scalar(*x),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, .. } => raw.clone(),
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{}", format_expr_compact(&base.node), field),
        Expr::Unary { op, expr } => {
            let p = match op {
                UnaryOp::Neg => "-",
                UnaryOp::BitNot => "~",
                UnaryOp::Not => "not ",
            };
            format!("{p}{}", format_expr_compact(&expr.node))
        }
        Expr::Binary { op, lhs, rhs } => {
            let op_s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            if matches!(op, BinOp::Pow) {
                format!("{}^{}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node))
            } else {
                format!("{} {op_s} {}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node))
            }
        }
        Expr::Call { callee, args, .. } => {
            let c = format_expr_compact(&callee.node);
            let a = args
                .iter()
                .map(|arg| format_expr_compact(&arg.value.node))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{c}({a})")
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr_compact(&start.node), format_expr_compact(&end.node))
        }
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter()
                .map(|x| format_expr_compact(&x.node))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::Card(inner) => format!("|{}|", format_expr_compact(&inner.node)),
        Expr::Prob(inner) => format!("Pr[{}]", format_expr_compact(&inner.node)),
        Expr::Realizes { proto, func } => {
            format!("{} realizes {}", format_expr_compact(&proto.node), format_expr_compact(&func.node))
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "{} indiff {} using {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node),
                format_expr_compact(&sim.node)
            ),
            None => format!(
                "{} indiff {}",
                format_expr_compact(&construction.node),
                format_expr_compact(&ideal.node)
            ),
        },
        _ => "<expr>".to_string(),
    }
}

pub fn canonical_assump_name(raw: &str) -> String {
    raw.chars().filter(|c| !c.is_whitespace()).collect()
}

fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(id) => id.clone(),
        Expr::Field { base, field } => format!("{}.{field}", callee_name(&base.node)),
        _ => format_expr_compact(expr),
    }
}

fn eval_const(expr: &Expr) -> Option<f64> {
    match expr {
        Expr::Int(n) => Some(*n as f64),
        Expr::BigInt(s) => s.parse::<f64>().ok(),
        Expr::Float(x) => Some(*x),
        Expr::Unary { op: UnaryOp::Neg, expr } => eval_const(&expr.node).map(|v| -v),
        Expr::Binary { op: BinOp::Add, lhs, rhs } => Some(eval_const(&lhs.node)? + eval_const(&rhs.node)?),
        Expr::Binary { op: BinOp::Sub, lhs, rhs } => Some(eval_const(&lhs.node)? - eval_const(&rhs.node)?),
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => Some(eval_const(&lhs.node)? * eval_const(&rhs.node)?),
        Expr::Binary { op: BinOp::Div, lhs, rhs } => {
            let d = eval_const(&rhs.node)?;
            if d.abs() <= 1e-12 {
                None
            } else {
                Some(eval_const(&lhs.node)? / d)
            }
        }
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => Some(eval_const(&lhs.node)?.powf(eval_const(&rhs.node)?)),
        _ => None,
    }
}

fn expr_as_sym_coeff(expr: &Expr) -> Option<SymCoeff> {
    if let Some(v) = eval_const(expr) {
        return Some(SymCoeff::constant(v));
    }
    match expr {
        Expr::Ident(id) => Some(SymCoeff::var(id.clone())),
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => {
            Some(expr_as_sym_coeff(&lhs.node)?.mul(&expr_as_sym_coeff(&rhs.node)?))
        }
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            let mut l = expr_as_sym_coeff(&lhs.node)?;
            l.add_assign(&expr_as_sym_coeff(&rhs.node)?);
            Some(l)
        }
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => {
            if let (Expr::Ident(id), Some(p)) = (&lhs.node, eval_const(&rhs.node)) {
                if (p - p.round()).abs() <= 1e-9 && p >= 0.0 {
                    let mut mono = BTreeMap::new();
                    if p.round() as u32 > 0 {
                        mono.insert(id.clone(), p.round() as u32);
                    }
                    let mut out = SymCoeff::default();
                    out.terms.insert(mono, 1.0);
                    return Some(out);
                }
            }
            None
        }
        _ => None,
    }
}

fn parse_pow2_expr(expr: &Expr) -> Option<(String, i32)> {
    let Expr::Binary { op: BinOp::Pow, lhs, rhs } = expr else {
        return None;
    };
    let base = eval_const(&lhs.node)?;
    if (base - 2.0).abs() > 1e-9 {
        return None;
    }
    match &rhs.node {
        Expr::Ident(sym) => Some((sym.clone(), 0)),
        Expr::Int(n) if *n >= 16 => Some((format!("{n}"), 0)),
        Expr::Binary { op: BinOp::Add, lhs: rl, rhs: rr } => {
            if let (Expr::Ident(sym), Some(off)) = (&rl.node, eval_const(&rr.node)) {
                return Some((sym.clone(), off.round() as i32));
            }
            if let (Some(off), Expr::Ident(sym)) = (eval_const(&rl.node), &rr.node) {
                return Some((sym.clone(), off.round() as i32));
            }
            None
        }
        Expr::Binary { op: BinOp::Sub, lhs: rl, rhs: rr } => {
            if let (Expr::Ident(sym), Some(off)) = (&rl.node, eval_const(&rr.node)) {
                return Some((sym.clone(), -(off.round() as i32)));
            }
            None
        }
        _ => None,
    }
}

fn normalize_numer_expr(expr: &Expr) -> (f64, String) {
    match expr {
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => {
            let mut terms = Vec::new();
            collect_add_terms(&lhs.node, &mut terms);
            terms.sort();
            let base_str = if terms.len() == 1 {
                terms[0].clone()
            } else {
                format!("({})", terms.join(" + "))
            };
            (1.0, format!("{base_str}^{}", format_expr_compact(&rhs.node)))
        }
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => {
            if let Some(c) = eval_const(&lhs.node) {
                let (rc, rn) = normalize_numer_expr(&rhs.node);
                return (c * rc, rn);
            }
            if let Some(c) = eval_const(&rhs.node) {
                let (lc, ln) = normalize_numer_expr(&lhs.node);
                return (c * lc, ln);
            }
            (1.0, format_expr_compact(expr))
        }
        _ => (1.0, format_expr_compact(expr)),
    }
}

fn collect_add_terms(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            collect_add_terms(&lhs.node, out);
            collect_add_terms(&rhs.node, out);
        }
        _ => out.push(format_expr_compact(expr)),
    }
}

fn numer_dominated_by(small: &str, big: &str) -> bool {
    if small == big {
        return true;
    }
    // Check `(q_H)^2` vs `(delta + q_H)^2`
    let (sb, sp) = split_base_pow(small);
    let (bb, bp) = split_base_pow(big);
    if sp == bp {
        let s_atoms: Vec<&str> = sb.trim_matches(|c| c == '(' || c == ')').split('+').map(str::trim).collect();
        let b_atoms: Vec<&str> = bb.trim_matches(|c| c == '(' || c == ')').split('+').map(str::trim).collect();
        return s_atoms.iter().all(|a| b_atoms.contains(a));
    }
    false
}

fn split_base_pow(s: &str) -> (&str, &str) {
    if let Some((b, p)) = s.rsplit_once('^') {
        (b.trim(), p.trim())
    } else {
        (s.trim(), "1")
    }
}

fn split_top_level_plus(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '+' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}
