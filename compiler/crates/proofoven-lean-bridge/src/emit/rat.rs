use super::cost_bound::{gcd_u64, split_top_level, strip_outer_parens};
use super::ident::lean_string;
use std::collections::BTreeMap;

/// Exact non-negative rational `num / den` (`den > 0`), matching `ProofOven.Kernel.NonNegRat`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct RatVal {
    num: u64,
    den: u64,
}

impl RatVal {
    fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    pub(super) fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    fn new(num: u64, den: u64) -> Self {
        let d = den.max(1);
        if num == 0 {
            return Self::zero();
        }
        let g = gcd_u64(num, d);
        Self {
            num: num / g,
            den: d / g,
        }
    }

    fn add(self, other: Self) -> Self {
        let num = self
            .num
            .saturating_mul(other.den)
            .saturating_add(other.num.saturating_mul(self.den));
        let den = self.den.saturating_mul(other.den).max(1);
        Self::new(num, den)
    }

    fn mul(self, other: Self) -> Self {
        Self::new(
            self.num.saturating_mul(other.num),
            self.den.saturating_mul(other.den).max(1),
        )
    }

    pub(super) fn is_zero(self) -> bool {
        self.num == 0
    }

    pub(super) fn to_lean(self) -> String {
        if self.num == 0 {
            "NonNegRat.zero".to_string()
        } else if self.den == 1 {
            format!("(NonNegRat.ofNat {})", self.num)
        } else {
            format!("(NonNegRat.mkPos {} {})", self.num, self.den)
        }
    }

    pub(super) fn parse_exact(raw: &str) -> Option<Self> {
        let s = strip_outer_parens(raw.trim());
        if s.is_empty() {
            return None;
        }
        if let Ok(n) = s.parse::<u64>() {
            return Some(Self::new(n, 1));
        }
        if let Some((l, r)) = split_top_level(s, '/') {
            let l_num = strip_outer_parens(l.trim()).parse::<u64>().ok()?;
            let r_den = strip_outer_parens(r.trim()).parse::<u64>().ok()?;
            if r_den > 0 {
                return Some(Self::new(l_num, r_den));
            }
        }
        if let Some((int_part, frac_part)) = s.split_once('.') {
            if int_part.chars().all(|c| c.is_ascii_digit())
                && !frac_part.is_empty()
                && frac_part.chars().all(|c| c.is_ascii_digit())
                && frac_part.len() <= 9
            {
                let den = 10u64.pow(frac_part.len() as u32);
                let i = int_part.parse::<u64>().ok()?;
                let f = frac_part.parse::<u64>().ok()?;
                let num = i.saturating_mul(den).saturating_add(f);
                return Some(Self::new(num, den));
            }
        }
        None
    }
}

/// Exact rational + symbolic linear advantage accumulator matching `ProofOven.Kernel.RatBound`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct RatBoundRepr {
    const_part: RatVal,
    sym_terms: BTreeMap<String, RatVal>,
}

impl RatBoundRepr {
    fn zero() -> Self {
        Self {
            const_part: RatVal::zero(),
            sym_terms: BTreeMap::new(),
        }
    }

    fn add_const(&mut self, r: RatVal) {
        if !r.is_zero() {
            self.const_part = self.const_part.add(r);
        }
    }

    fn add_term(&mut self, key: String, coeff: RatVal) {
        if coeff.is_zero() || key.is_empty() {
            return;
        }
        self.sym_terms
            .entry(key)
            .and_modify(|existing| *existing = existing.add(coeff))
            .or_insert(coeff);
    }

    fn add_assign(&mut self, other: &Self) {
        self.add_const(other.const_part);
        for (k, &v) in &other.sym_terms {
            self.add_term(k.clone(), v);
        }
    }

    fn scale(&self, factor: RatVal) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut out = Self::zero();
        out.const_part = self.const_part.mul(factor);
        for (k, &v) in &self.sym_terms {
            out.add_term(k.clone(), v.mul(factor));
        }
        out
    }

    fn mul_sym_factor(&self, sym_factor: &str) -> Self {
        let mut out = Self::zero();
        let norm_f = canonicalize_sym_key(sym_factor);
        if !self.const_part.is_zero() {
            out.add_term(norm_f.clone(), self.const_part);
        }
        for (k, &v) in &self.sym_terms {
            let mut parts: Vec<String> = split_mul_factors(k);
            parts.extend(split_mul_factors(&norm_f));
            parts.sort();
            out.add_term(parts.join(" * "), v);
        }
        out
    }

    pub(super) fn parse(input: &str) -> Self {
        let s = strip_outer_parens(input.trim());
        if s.is_empty() || s == "0" || s == "0.0" {
            return Self::zero();
        }

        // Top-level sum: split recursively so order is canonical.
        if let Some((l, r)) = split_top_level(s, '+') {
            let mut acc = Self::parse(l);
            acc.add_assign(&Self::parse(r));
            return acc;
        }

        // Exact rational constant (integer, fraction `a/b`, decimal `0.25`)
        if let Some(r) = RatVal::parse_exact(s) {
            let mut out = Self::zero();
            out.add_const(r);
            return out;
        }

        // Top-level product: extract numeric/rational coefficients and distribute over sums.
        if let Some((l, r)) = split_top_level(s, '*') {
            let l_clean = strip_outer_parens(l.trim());
            let r_clean = strip_outer_parens(r.trim());
            if let Some(c) = RatVal::parse_exact(l_clean) {
                return Self::parse(r_clean).scale(c);
            }
            if let Some(c) = RatVal::parse_exact(r_clean) {
                return Self::parse(l_clean).scale(c);
            }
            if split_top_level(l_clean, '+').is_some() {
                return Self::parse(l_clean).mul_sym_factor(r_clean);
            }
            if split_top_level(r_clean, '+').is_some() {
                return Self::parse(r_clean).mul_sym_factor(l_clean);
            }
            // Both sides are symbolic factors (possibly containing nested numeric factors).
            let mut coeff = RatVal::one();
            let mut sym_factors = Vec::new();
            collect_product_factors(s, &mut coeff, &mut sym_factors);
            sym_factors.sort();
            let mut out = Self::zero();
            if sym_factors.is_empty() {
                out.add_const(coeff);
            } else {
                out.add_term(sym_factors.join(" * "), coeff);
            }
            return out;
        }

        // Division by positive constant integer: `(expr) / d` -> `(1/d) * expr`
        if let Some((l, r)) = split_top_level(s, '/') {
            let l_clean = strip_outer_parens(l.trim());
            let r_clean = strip_outer_parens(r.trim());
            if let Ok(den) = r_clean.parse::<u64>() {
                if den > 0 {
                    return Self::parse(l_clean).scale(RatVal::new(1, den));
                }
            }
        }

        let mut out = Self::zero();
        out.add_term(canonicalize_sym_key(s), RatVal::one());
        out
    }

    pub(super) fn to_lean(&self) -> String {
        if self.const_part.is_zero() && self.sym_terms.is_empty() {
            return "RatBound.zero".to_string();
        }
        let terms_str = if self.sym_terms.is_empty() {
            "[]".to_string()
        } else {
            let inner = self
                .sym_terms
                .iter()
                .map(|(k, v)| format!("({}, {})", lean_string(k), v.to_lean()))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{inner}]")
        };
        format!(
            "{{ constPart := {}, symTerms := {} }}",
            self.const_part.to_lean(),
            terms_str
        )
    }
}

fn canonicalize_sym_key(raw: &str) -> String {
    let s = strip_outer_parens(raw.trim());
    let collapsed: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
    collapsed
        .replace(" * ", "*")
        .replace('*', " * ")
        .replace(" / ", "/")
        .replace('/', " / ")
        .replace(" ^ ", "^")
        .replace(" ^", "^")
        .replace("^ ", "^")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

fn split_mul_factors(s: &str) -> Vec<String> {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        let mut out = split_mul_factors(l);
        out.extend(split_mul_factors(r));
        out
    } else {
        vec![canonicalize_sym_key(clean)]
    }
}

fn collect_product_factors(s: &str, coeff: &mut RatVal, syms: &mut Vec<String>) {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        collect_product_factors(l, coeff, syms);
        collect_product_factors(r, coeff, syms);
    } else if let Some(c) = RatVal::parse_exact(clean) {
        *coeff = coeff.mul(c);
    } else if !clean.is_empty() {
        syms.push(canonicalize_sym_key(clean));
    }
}

pub(super) fn emit_rat_bound(loss_expr: &str) -> String {
    RatBoundRepr::parse(loss_expr).to_lean()
}
