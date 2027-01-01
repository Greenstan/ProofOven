use super::common::find_secparam_value;
use super::slice2_mac_lower::eval_const_bits_expr;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use proofoven_prover::bound_algebra::{ExactRat, StatTerm, format_expr_compact, parse_bound_ast_lower_with_consts};
use proofoven_prover::estimator::RefineProfile;
use proofoven_syntax::{BinOp, Expr, Spanned, TopDecl, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

/// R5-PRV-01 / AUD-EST-5: Parse arbitrary-precision `BigUint` expressions (decimal, `2^128`,
/// `a * b`, `a + b`, secparam identifiers) from `refine` profile values. Rejects negative numbers,
/// zero, floats, and unparseable syntax — NEVER silently falls back to `16`!
fn parse_biguint_profile_expr(raw: &str, decls: &[&Spanned<TopDecl>]) -> Result<BigUint, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty numeric profile value".to_string());
    }
    if s.starts_with('-') {
        return Err(format!("negative profile value `{s}` is forbidden"));
    }
    let expr = proofoven_syntax::parse_expr(s)
        .map_err(|e| format!("failed to parse profile numeric expression `{s}`: {e:?}"))?;

    fn eval(e: &Expr, decls: &[&Spanned<TopDecl>]) -> Result<BigUint, String> {
        match e {
            Expr::Int(n) => {
                if *n < 0 {
                    Err(format!("negative integer {n} in profile expression"))
                } else {
                    Ok(BigUint::from(*n as u64))
                }
            }
            Expr::BigInt(raw_lit) => {
                let cleaned: String = raw_lit.chars().filter(|c| *c != '_').collect();
                BigUint::parse_bytes(cleaned.as_bytes(), 10)
                    .ok_or_else(|| format!("invalid integer literal `{raw_lit}`"))
            }
            Expr::Ident(name) => find_secparam_value(decls, name)
                .map(BigUint::from)
                .ok_or_else(|| format!("unknown identifier `{name}` in profile expression")),
            Expr::Binary { op, lhs, rhs } => {
                let l = eval(&lhs.node, decls)?;
                let r = eval(&rhs.node, decls)?;
                match op {
                    BinOp::Add => Ok(l + r),
                    BinOp::Mul => Ok(l * r),
                    BinOp::Pow => {
                        let exp = r
                            .to_u32()
                            .filter(|&e| e <= 4096)
                            .ok_or_else(|| format!("exponent `{r}` out of range 0..=4096"))?;
                        Ok(l.pow(exp))
                    }
                    other => Err(format!("unsupported operator `{other:?}` in profile value")),
                }
            }
            other => Err(format!(
                "unsupported expression `{}` in profile value",
                format_expr_compact(other)
            )),
        }
    }

    eval(&expr.node, decls)
}

pub(super) fn parse_profile_query_param(
    profile: &RefineProfile,
    keys: &[&str],
    decls: &[&Spanned<TopDecl>],
) -> Result<Option<BigUint>, String> {
    for (k, raw) in &profile.explicit_params {
        if keys.iter().any(|want| k.eq_ignore_ascii_case(want)) {
            let val = parse_biguint_profile_expr(raw, decls)
                .map_err(|e| format!("invalid profile parameter `{k} = {raw}`: {e}"))?;
            return Ok(Some(val));
        }
    }
    Ok(None)
}

fn collect_enclosing_module_params(
    items: &[Spanned<TopDecl>],
    theorem_name: &str,
    out: &mut BTreeMap<String, Expr>,
) -> bool {
    // Only match unambiguously when the bare theorem name belongs to a single module path
    // (avoiding cross-module shadowing collisions).
    fn count_matches(body: &[Spanned<TopDecl>], theorem_name: &str) -> usize {
        body.iter()
            .map(|item| match &item.node {
                TopDecl::Theorem { name, .. } => usize::from(name == theorem_name),
                TopDecl::Module { body: inner, .. } => count_matches(inner, theorem_name),
                _ => 0,
            })
            .sum()
    }
    if count_matches(items, theorem_name) != 1 {
        return false;
    }

    for item in items {
        if let TopDecl::Module { params, body, .. } = &item.node {
            if count_matches(body, theorem_name) == 1 {
                for p in params {
                    if let Some(def) = &p.default {
                        out.insert(p.name.clone(), def.node.clone());
                    }
                }
                collect_enclosing_module_params(body, theorem_name, out);
                return true;
            }
        }
    }
    false
}

fn collect_mac_bound_consts(
    items: &[Spanned<TopDecl>],
    decls: &[&Spanned<TopDecl>],
    theorem_name: &str,
    profile_lambda: Option<u32>,
) -> BTreeMap<String, Expr> {
    let mut consts = BTreeMap::new();
    // Outer-to-inner module parameters so nested modules shadow enclosing defaults.
    collect_enclosing_module_params(items, theorem_name, &mut consts);
    // `collect_theorem_scope_decls` pushes inner decls before outer decls, so reverse so inner wins.
    for d in decls.iter().rev() {
        match &d.node {
            TopDecl::SecParam {
                name,
                default: Some(def),
            } => {
                consts.insert(name.clone(), def.node.clone());
            }
            TopDecl::Const { name, value, .. } => {
                consts.insert(name.clone(), value.node.clone());
            }
            _ => {}
        }
    }
    if let Some(pl) = profile_lambda {
        let should_override = match consts.get("lambda") {
            None => true,
            Some(existing) => eval_const_bits_expr(existing, decls).is_some_and(|dl| pl < dl),
        };
        if should_override {
            consts.insert("lambda".to_string(), Expr::Int(pl as i128));
        }
    }
    consts
}

fn eval_mac_numer_exact(
    expr: &Expr,
    q_v: &BigUint,
    q_t: &BigUint,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> Result<ExactRat, String> {
    match expr {
        Expr::Int(n) => Ok(ExactRat::from_i128(*n)),
        Expr::BigInt(raw) => {
            let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
            ExactRat::from_decimal_str(&cleaned)
                .ok_or_else(|| format!("invalid integer literal `{raw}` in MAC bound"))
        }
        Expr::Float(x) if x.is_finite() => Ok(ExactRat::from_f64(*x)),
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_v") || v == "q" => {
            ExactRat::from_decimal_str(&q_v.to_str_radix(10))
                .ok_or_else(|| format!("failed to convert q_V={q_v} to exact rational"))
        }
        Expr::Ident(v) if v.eq_ignore_ascii_case("q_t") => {
            ExactRat::from_decimal_str(&q_t.to_str_radix(10))
                .ok_or_else(|| format!("failed to convert q_T={q_t} to exact rational"))
        }
        Expr::Ident(name) => {
            let rhs = consts
                .get(name)
                .ok_or_else(|| format!("unresolved symbol `{name}` in MAC guessing bound"))?;
            if !visiting.insert(name.clone()) {
                return Err(format!("cyclic constant `{name}` in MAC guessing bound"));
            }
            let val = eval_mac_numer_exact(rhs, q_v, q_t, consts, visiting);
            visiting.remove(name);
            val
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Ok(eval_mac_numer_exact(&inner.node, q_v, q_t, consts, visiting)?.neg()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .add(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .sub(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Ok(eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?
            .mul(&eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?)),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let n = eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?;
            let d = eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?;
            n.div(&d)
                .ok_or_else(|| "division by zero in MAC guessing bound".to_string())
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base = eval_mac_numer_exact(&lhs.node, q_v, q_t, consts, visiting)?;
            let exp_r = eval_mac_numer_exact(&rhs.node, q_v, q_t, consts, visiting)?;
            let exp_i = exp_r
                .to_i64_if_int()
                .and_then(|e| i32::try_from(e).ok())
                .filter(|&e| (-4096..=4096).contains(&e))
                .ok_or_else(|| format!("unsupported exponent `{}` in MAC guessing bound", exp_r))?;
            base.pow_i32(exp_i)
                .ok_or_else(|| format!("exponent overflow `{base}^{exp_i}` in MAC guessing bound"))
        }
        other => Err(format!(
            "unsupported expression `{}` in MAC guessing bound numerator",
            format_expr_compact(other)
        )),
    }
}

pub(super) fn extract_mac_guessing_fraction(
    bound_expr: Option<&Expr>,
    q_v: &BigUint,
    q_t: &BigUint,
    decls: &[&Spanned<TopDecl>],
    module_items: &[Spanned<TopDecl>],
    theorem_name: &str,
    profile_lambda: Option<u32>,
) -> Result<(String, String), String> {
    let Some(expr) = bound_expr else {
        return Err("theorem has no declared `bound:` expression".to_string());
    };
    let consts = collect_mac_bound_consts(module_items, decls, theorem_name, profile_lambda);
    let bound = parse_bound_ast_lower_with_consts(expr, &consts);
    if bound.has_negative_term() {
        return Err(format!(
            "claimed bound `{}` contains a negative term",
            bound.format_canonical()
        ));
    }
    let mut total = bound.exact_constant.clone();
    for (st, coeff) in &bound.exact_stat_terms {
        match st {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                let exp_bits = match pow2_sym.parse::<u32>() {
                    Ok(bits) if bits <= 4096 => bits,
                    Ok(bits) => {
                        return Err(format!(
                            "exponent `2^{bits}` in `{}` exceeds Slice 2 bound limit (4096)",
                            st.format_atom()
                        ));
                    }
                    Err(_) => {
                        let resolved = consts
                            .get(pow2_sym)
                            .and_then(|e| eval_const_bits_expr(e, decls))
                            .or_else(|| find_secparam_value(decls, pow2_sym));
                        resolved.ok_or_else(|| {
                            format!(
                                "could not resolve exponent symbol `{pow2_sym}` in claimed guessing bound `{}`",
                                st.format_atom()
                            )
                        })?
                    }
                };
                let numer_ast = proofoven_syntax::parse_expr(numer).map_err(|e| {
                    format!(
                        "could not parse numerator `{numer}` in claimed guessing bound `{}`: {e:?}",
                        st.format_atom()
                    )
                })?;
                let mut visiting = BTreeSet::new();
                let numer_rat =
                    eval_mac_numer_exact(&numer_ast.node, q_v, q_t, &consts, &mut visiting)?;
                let term = coeff
                    .mul(&numer_rat)
                    .mul(&ExactRat::pow2_i32(-(exp_bits as i32)));
                if term.is_neg() {
                    return Err(format!(
                        "claimed guessing bound term `{}` evaluates to negative value {}",
                        st.format_atom(),
                        term.format_exact()
                    ));
                }
                total = total.add(&term);
            }
            StatTerm::Negl(p) => {
                return Err(format!(
                    "could not extract concrete guessing fraction from asymptotic `negl({p})`"
                ));
            }
            StatTerm::Raw(r) => {
                return Err(format!(
                    "could not extract claimed guessing bound from unparsed term `{r}`"
                ));
            }
        }
    }
    Ok((total.numerator_decimal(), total.denominator_decimal()))
}

#[cfg(test)]
mod mac_bound_extractor_tests {
    use super::super::common::find_theorem_decl;
    use super::*;
    use crate::certcheck_v3_bridge::collect_theorem_scope_decls;

    /// Compute exact base-10 decimal string for `2^exp` without external bigint crates.
    fn pow2_decimal_string(exp: u32) -> String {
        let mut digits: Vec<u8> = vec![1];
        for _ in 0..exp {
            let mut carry = 0u16;
            for d in &mut digits {
                let v = (*d as u16) * 2 + carry;
                *d = (v % 10) as u8;
                carry = v / 10;
            }
            while carry > 0 {
                digits.push((carry % 10) as u8);
                carry /= 10;
            }
        }
        digits
            .into_iter()
            .rev()
            .map(|d| (b'0' + d) as char)
            .collect()
    }


    fn extract_from_src(src: &str, thm_name: &str, q_v: u64) -> Result<(String, String), String> {
        let ast = proofoven_syntax::parse(src).expect("parse src");
        let decls = collect_theorem_scope_decls(&ast.items, thm_name);
        let bound_ast = find_theorem_decl(&decls, thm_name)
            .and_then(|(_, headers, _, _)| headers.bound.as_ref().map(|b| &b.node));
        let q_v_big = BigUint::from(q_v);
        let q_t_big = BigUint::from(16u64);
        extract_mac_guessing_fraction(
            bound_ast,
            &q_v_big,
            &q_t_big,
            &decls,
            &ast.items,
            thm_name,
            None,
        )
    }

    #[test]
    fn rt_7_2_mac_extractor_substitutes_lambda_and_normalizes_spellings() {
        let base = |bound: &str| {
            format!(
                r#"
level L3
module M(secparam lambda = 128):
  const TWO = 2
  theorem t
    assuming PRF(F)
    claim: Mac is EUF_CMA
    bound: {bound}
  proof:
    by reduce PRF(F) using R
"#
            )
        };
        let expected_16 = extract_from_src(&base("Adv(PRF(F)) + q_V / 2^128"), "t", 16).unwrap();
        assert_eq!(expected_16.0, "1");
        assert_eq!(expected_16.1, pow2_decimal_string(124));

        // q_V / 2^lambda substitutes enclosing module secparam lambda = 128.
        let lambda_res =
            extract_from_src(&base("Adv(PRF(F)) + q_V / 2^lambda"), "t", 16).unwrap();
        assert_eq!(lambda_res, expected_16);

        // Equivalent multiplicative / fractional spellings for q_V^2 / 2^128.
        let q_v = 1u64 << 40;
        let expected_sq =
            extract_from_src(&base("Adv(PRF(F)) + q_V^2 / 2^128"), "t", q_v).unwrap();
        assert_eq!(expected_sq.0, "1");
        assert_eq!(expected_sq.1, pow2_decimal_string(48));

        for form in [
            "Adv(PRF(F)) + 1 / 2^128 * q_V^2",
            "Adv(PRF(F)) + q_V^2 * (1 / 2^128)",
            "Adv(PRF(F)) + q_V^2 / 2^(64 + 64)",
            "Adv(PRF(F)) + q_V^2 / (2^64 * 2^64)",
            "Adv(PRF(F)) + q_V^2 * 2^(-128)",
            "Adv(PRF(F)) + (q_V / 2^64)^2",
            "Adv(PRF(F)) + q_V^3 / (q_V * 2^128)",
            "Adv(PRF(F)) + q_V / 2^128 * q_V",
            "Adv(PRF(F)) + q_V^2 / 2^64 / 2^64",
            "Adv(PRF(F)) + q_V^2 / 2^128 / 1",
            "Adv(PRF(F)) + q_V^2 / 2^128 - 0",
            "Adv(PRF(F)) + q_V^2 / 2^256 * 2^128",
            "Adv(PRF(F)) + TWO * q_V^2 / 2^129",
        ] {
            let got = extract_from_src(&base(form), "t", q_v).unwrap_or_else(|e| {
                panic!("form `{form}` failed extraction: {e}")
            });
            assert_eq!(got, expected_sq, "form `{form}` mismatched canonical fraction");
        }

        // Exact birthday form q_V * (q_V - 1) / 2^129 at q_V = 16 -> 240 / 2^129 = 15 / 2^125.
        let bday = extract_from_src(&base("Adv(PRF(F)) + q_V * (q_V - 1) / 2^129"), "t", 16)
            .expect("birthday form");
        assert_eq!(bday, ("15".to_string(), pow2_decimal_string(125)));

        // Genuinely unparseable bound returns Err (NEVER fabricates 0/1!).
        let err = extract_from_src(&base("Adv(PRF(F)) + mystery_unparsed"), "t", 16)
            .expect_err("unparsed bound must error rather than fabricate 0/1");
        assert!(err.contains("could not extract"), "unexpected err: {err}");

        // Genuinely omitted guessing term (`Adv(PRF(F))`) extracts exact 0/1.
        let zero = extract_from_src(&base("Adv(PRF(F))"), "t", 16).unwrap();
        assert_eq!(zero, ("0".to_string(), "1".to_string()));
    }
}
