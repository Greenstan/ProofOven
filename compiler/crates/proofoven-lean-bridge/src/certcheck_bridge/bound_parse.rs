//! Exact `RatBound` parser matching `emit.rs`'s `RatBoundRepr`.

use proofoven_certcheck::{NonNegRat, RatBound};
use std::collections::BTreeMap;

pub(super) fn strip_outer_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        if !(t.starts_with('(') && t.ends_with(')')) {
            return t;
        }
        let mut depth = 0usize;
        let mut wraps_all = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

pub(super) fn split_top_level(s: &str, op: char) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut bracket = 0usize;
    let mut last_match = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            c if c == op && depth == 0 && bracket == 0 => {
                if idx > 0 && idx + c.len_utf8() < s.len() {
                    last_match = Some((idx, c.len_utf8()));
                }
            }
            _ => {}
        }
    }
    let (idx, len) = last_match?;
    Some((&s[..idx], &s[idx + len..]))
}

pub(super) fn parse_exact_rat(raw: &str) -> Option<NonNegRat> {
    let s = strip_outer_parens(raw.trim());
    if s.is_empty() {
        return None;
    }
    if let Ok(n) = s.parse::<u64>() {
        return Some(NonNegRat::from_u64(n));
    }
    if let Some((l, r)) = split_top_level(s, '/') {
        let l_num = strip_outer_parens(l.trim()).parse::<u64>().ok()?;
        let r_den = strip_outer_parens(r.trim()).parse::<u64>().ok()?;
        if r_den > 0 {
            return NonNegRat::from_u64_ratio(l_num, r_den).ok();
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
            return NonNegRat::from_u64_ratio(num, den).ok();
        }
    }
    None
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

fn collect_product_factors(s: &str, coeff: &mut NonNegRat, syms: &mut Vec<String>) {
    let clean = strip_outer_parens(s.trim());
    if let Some((l, r)) = split_top_level(clean, '*') {
        collect_product_factors(l, coeff, syms);
        collect_product_factors(r, coeff, syms);
    } else if let Some(c) = parse_exact_rat(clean) {
        *coeff = coeff.mul_exact(&c);
    } else if !clean.is_empty() {
        syms.push(canonicalize_sym_key(clean));
    }
}

fn add_bound_term(bound: &mut RatBound, key: String, coeff: NonNegRat) {
    if coeff.is_zero() || key.is_empty() {
        return;
    }
    bound
        .terms
        .entry(key)
        .and_modify(|existing| *existing = existing.add_exact(&coeff))
        .or_insert(coeff);
}

fn add_bound_assign(dst: &mut RatBound, src: &RatBound) {
    dst.const_part = dst.const_part.add_exact(&src.const_part);
    for (k, v) in &src.terms {
        add_bound_term(dst, k.clone(), v.clone());
    }
}

fn scale_bound(b: &RatBound, factor: &NonNegRat) -> RatBound {
    if factor.is_zero() {
        return RatBound::zero();
    }
    let mut out = RatBound {
        const_part: b.const_part.mul_exact(factor),
        terms: BTreeMap::new(),
    };
    for (k, v) in &b.terms {
        add_bound_term(&mut out, k.clone(), v.mul_exact(factor));
    }
    out
}

fn mul_sym_factor(b: &RatBound, sym_factor: &str) -> RatBound {
    let mut out = RatBound::zero();
    let norm_f = canonicalize_sym_key(sym_factor);
    if !b.const_part.is_zero() {
        add_bound_term(&mut out, norm_f.clone(), b.const_part.clone());
    }
    for (k, v) in &b.terms {
        let mut parts = split_mul_factors(k);
        parts.extend(split_mul_factors(&norm_f));
        parts.sort();
        add_bound_term(&mut out, parts.join(" * "), v.clone());
    }
    out
}

/// Parse a ProofOven symbolic/rational bound string into an exact `proofoven_certcheck::RatBound`.
pub fn parse_rat_bound(input: &str) -> RatBound {
    let s = strip_outer_parens(input.trim());
    if s.is_empty() || s == "0" || s == "0.0" {
        return RatBound::zero();
    }

    if let Some((l, r)) = split_top_level(s, '+') {
        let mut acc = parse_rat_bound(l);
        add_bound_assign(&mut acc, &parse_rat_bound(r));
        acc.canonicalize();
        return acc;
    }

    if let Some(r) = parse_exact_rat(s) {
        return RatBound::of_rat(r);
    }

    if let Some((l, r)) = split_top_level(s, '*') {
        let l_clean = strip_outer_parens(l.trim());
        let r_clean = strip_outer_parens(r.trim());
        if let Some(c) = parse_exact_rat(l_clean) {
            return scale_bound(&parse_rat_bound(r_clean), &c);
        }
        if let Some(c) = parse_exact_rat(r_clean) {
            return scale_bound(&parse_rat_bound(l_clean), &c);
        }
        if split_top_level(l_clean, '+').is_some() {
            return mul_sym_factor(&parse_rat_bound(l_clean), r_clean);
        }
        if split_top_level(r_clean, '+').is_some() {
            return mul_sym_factor(&parse_rat_bound(r_clean), l_clean);
        }
        let mut coeff = NonNegRat::one();
        let mut sym_factors = Vec::new();
        collect_product_factors(s, &mut coeff, &mut sym_factors);
        sym_factors.sort();
        return if sym_factors.is_empty() {
            RatBound::of_rat(coeff)
        } else {
            RatBound::of_term(sym_factors.join(" * "), coeff)
        };
    }

    if let Some((l, r)) = split_top_level(s, '/') {
        let l_clean = strip_outer_parens(l.trim());
        let r_clean = strip_outer_parens(r.trim());
        if let Ok(den) = r_clean.parse::<u64>() {
            if den > 0 {
                if let Ok(inv) = NonNegRat::from_u64_ratio(1, den) {
                    return scale_bound(&parse_rat_bound(l_clean), &inv);
                }
            }
        }
    }

    RatBound::of_term(canonicalize_sym_key(s), NonNegRat::one())
}
