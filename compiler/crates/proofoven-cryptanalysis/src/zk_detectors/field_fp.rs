//! Exact F_p field arithmetic, constant integer evaluation, and prime modulus detection.

use super::scope::resolve_type_alias;
use super::DEFAULT_ZK_PRIME;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_solver::is_prime_bigint;
use proofoven_syntax::*;
use std::collections::BTreeMap;

fn parse_suffixed_prime_name(seg: &str) -> Option<Result<BigInt, String>> {
    let lower = seg.to_ascii_lowercase();
    for prefix in ["field_", "fp_", "gf_", "zp_", "z_", "f_"] {
        if let Some(rest) = lower.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                if let Some(cand) = parse_bigint_literal(rest) {
                    if cand >= BigInt::from(2u32) && is_prime_bigint(&cand) {
                        return Some(Ok(cand));
                    }
                    return Some(Err(format!(
                        "type `{seg}` modulus `{cand}` is not a prime >= 2"
                    )));
                }
            }
        }
    }
    None
}

fn validate_declared_prime(expr: &Expr, label: &str) -> Result<BigInt, String> {
    let Some(cand) = eval_const_bigint(expr) else {
        return Err(format!("{label} modulus could not be evaluated to an integer"));
    };
    if cand < BigInt::from(2u32) || !is_prime_bigint(&cand) {
        return Err(format!("{label} modulus `{cand}` is not a prime >= 2"));
    }
    Ok(cand)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn detect_circuit_prime_checked(
    attrs: &[Attr],
    state: &[(String, Spanned<Expr>)],
    public_params: &[Param],
    private_params: &[Param],
    ret_ty: Option<&TypeExpr>,
    local_aliases: &BTreeMap<String, TypeExpr>,
    qualified_aliases: &BTreeMap<String, TypeExpr>,
    top_prime: Option<&BigInt>,
    top_prime_err: &Option<String>,
) -> Result<(BigInt, bool), String> {
    let mut declared: Option<(BigInt, String)> = None;
    let mut record = |cand_res: Result<BigInt, String>, label: String| -> Result<(), String> {
        let cand = cand_res?;
        if let Some((prev, prev_label)) = &declared {
            if *prev != cand {
                return Err(format!(
                    "conflicting field modulus declarations: {prev_label} = {prev} vs {label} = {cand}"
                ));
            }
        } else {
            declared = Some((cand, label));
        }
        Ok(())
    };

    for attr in attrs {
        if matches!(
            attr.name.to_ascii_lowercase().as_str(),
            "prime" | "field" | "modulus" | "fp"
        ) {
            let label = format!("@{}", attr.name);
            if let Some(arg) = attr.args.first() {
                record(validate_declared_prime(&arg.value.node, &label), label)?;
            } else {
                return Err(format!("{label} attribute is missing modulus argument"));
            }
        }
    }
    for (k, v) in state {
        if matches!(
            k.to_ascii_lowercase().as_str(),
            "p" | "prime" | "modulus" | "field_prime"
        ) {
            let label = format!("state.{k}");
            record(validate_declared_prime(&v.node, &label), label)?;
        }
    }

    let check_ty = |ty: &TypeExpr, label: &str, rec: &mut dyn FnMut(Result<BigInt, String>, String) -> Result<(), String>| -> Result<(), String> {
        let resolved = resolve_type_alias(ty, local_aliases, qualified_aliases, 16);
        if let TypeExpr::Named { path, args } = resolved {
            let is_field = path.iter().any(|s| {
                matches!(
                    s.to_ascii_lowercase().as_str(),
                    "field" | "fp" | "gf" | "zp" | "z" | "f"
                )
            });
            if is_field {
                for a in args {
                    if let Some(e) = unwrap_type_arg_expr(a) {
                        rec(
                            validate_declared_prime(&e.node, "Field(...)"),
                            format!("Field({label})"),
                        )?;
                    }
                }
            }
            if args.is_empty() {
                if let Some(seg) = path.last() {
                    if let Some(res) = parse_suffixed_prime_name(seg) {
                        rec(res, format!("{seg}({label})"))?;
                    }
                }
            }
        }
        Ok(())
    };

    for param in public_params.iter().chain(private_params.iter()) {
        if let Some(ty) = &param.ty {
            check_ty(ty, &param.name, &mut record)?;
        }
    }
    if let Some(rt) = ret_ty {
        check_ty(rt, "return", &mut record)?;
    }

    // Circuit's own explicit modulus ALWAYS takes precedence over enclosing scope
    // prime declarations or unrelated scope conflicts (`Kimi:RT-1-44`).
    if let Some((p, _)) = declared {
        return Ok((p, true));
    }
    if let Some(err) = top_prime_err {
        return Err(err.clone());
    }
    Ok(match top_prime {
        Some(p) => (p.clone(), true),
        None => (BigInt::from(DEFAULT_ZK_PRIME), false),
    })
}



pub(super) fn fp_norm(x: &BigInt, p: &BigInt) -> BigInt {
    let r = x % p;
    if r.is_negative() {
        r + p
    } else {
        r
    }
}

pub(super) fn fp_add(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a + b), p)
}

pub(super) fn fp_sub(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a - b), p)
}

pub(super) fn fp_mul(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a * b), p)
}

pub(super) fn fp_neg(a: &BigInt, p: &BigInt) -> BigInt {
    let n = fp_norm(a, p);
    if n.is_zero() {
        n
    } else {
        p - n
    }
}

pub(super) fn fp_inv(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let a_norm = fp_norm(a, p);
    if a_norm.is_zero() {
        return None;
    }
    let egcd = a_norm.extended_gcd(p);
    if egcd.gcd == BigInt::one() {
        Some(fp_norm(&egcd.x, p))
    } else {
        None
    }
}

pub(super) fn fp_pow(base: &BigInt, exp: &BigInt, p: &BigInt) -> Option<BigInt> {
    let b = fp_norm(base, p);
    if exp.is_negative() {
        let inv = fp_inv(&b, p)?;
        let pos_exp = -exp;
        Some(inv.modpow(&pos_exp, p))
    } else {
        Some(b.modpow(exp, p))
    }
}

/// Compute a square root `r` of `a` mod odd prime `p` via Tonelli-Shanks (`r^2 == a (mod p)`).
pub(super) fn fp_sqrt(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let n = fp_norm(a, p);
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let two = BigInt::from(2u32);
    if p <= &two {
        return None;
    }
    let p_minus_1: BigInt = p - BigInt::one();
    let half_pm1: BigInt = &p_minus_1 >> 1usize;
    // Euler's criterion: n^((p-1)/2) == 1 (mod p)
    if n.modpow(&half_pm1, p) != BigInt::one() {
        return None;
    }

    // Factor p - 1 = q * 2^s with q odd
    let mut q = p_minus_1.clone();
    let mut s = 0usize;
    while (&q & BigInt::one()).is_zero() {
        q >>= 1usize;
        s += 1;
    }

    if s == 1 {
        let exp: BigInt = (p + BigInt::one()) >> 2usize;
        let r = n.modpow(&exp, p);
        return if fp_mul(&r, &r, p) == n { Some(r) } else { None };
    }

    // Find a quadratic non-residue z
    let mut z = BigInt::from(2u32);
    while z.modpow(&half_pm1, p) != p_minus_1 {
        z += BigInt::one();
    }

    let mut m = s;
    let mut c = z.modpow(&q, p);
    let mut t = n.modpow(&q, p);
    let mut r = n.modpow(&((&q + BigInt::one()) >> 1usize), p);

    while t != BigInt::one() {
        let mut i = 1usize;
        let mut t2i = fp_mul(&t, &t, p);
        while t2i != BigInt::one() {
            t2i = fp_mul(&t2i, &t2i, p);
            i += 1;
            if i >= m {
                return None;
            }
        }
        let exp = BigInt::one() << (m - i - 1);
        let b = c.modpow(&exp, p);
        m = i;
        c = fp_mul(&b, &b, p);
        t = fp_mul(&t, &c, p);
        r = fp_mul(&r, &b, p);
    }

    if fp_mul(&r, &r, p) == n {
        // Normalize to the smaller canonical root min(r, p - r)
        let neg_r = fp_neg(&r, p);
        Some(if r <= neg_r { r } else { neg_r })
    } else {
        None
    }
}

pub(super) fn parse_bigint_literal(s: &str) -> Option<BigInt> {
    let cleaned = s.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        BigInt::parse_bytes(hex.as_bytes(), 16)
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
    }
}

pub(super) fn eval_const_bigint(expr: &Expr) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => parse_bigint_literal(s),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(-eval_const_bigint(&expr.node)?),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_bigint(&lhs.node)?;
            let r = eval_const_bigint(&rhs.node)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Pow => {
                    let e = r.to_u32()?;
                    if e > 512 {
                        return None;
                    }
                    Some(l.pow(e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}



pub(super) fn unwrap_type_arg_expr(arg: &TypeArg) -> Option<&Spanned<Expr>> {
    match arg {
        TypeArg::Expr(e) => Some(e),
        TypeArg::Named { value, .. } => unwrap_type_arg_expr(value),
        TypeArg::Type(_) | TypeArg::Star => None,
    }
}
