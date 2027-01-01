//! Pure F_p polynomial extraction and prime-modulus resolution for AC4 ZK auditing.

use num_bigint::BigInt;
use proofoven_solver::FpPoly;
use proofoven_syntax::{
    Attr, BinOp, Expr, Param, Pattern, Spanned, Stmt, TopDecl, TypeArg, TypeExpr, UnaryOp,
};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn eval_const_bigint_ac4(expr: &Expr) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => {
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
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(-eval_const_bigint_ac4(&expr.node)?),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_bigint_ac4(&lhs.node)?;
            let r = eval_const_bigint_ac4(&rhs.node)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Pow => {
                    let e = u32::try_from(r).ok()?;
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

fn unwrap_ac4_type_arg_expr(arg: &TypeArg) -> Option<&Spanned<Expr>> {
    match arg {
        TypeArg::Expr(e) => Some(e),
        TypeArg::Named { value, .. } => unwrap_ac4_type_arg_expr(value),
        TypeArg::Type(_) | TypeArg::Star => None,
    }
}

fn validate_ac4_prime_expr(expr: &Expr, label: &str) -> Result<BigInt, String> {
    let Some(cand) = eval_const_bigint_ac4(expr) else {
        return Err(format!("{label} modulus could not be evaluated to an integer"));
    };
    if !proofoven_solver::is_prime_bigint(&cand) {
        return Err(format!(
            "{label} modulus {cand} is not a prime >= 2; refusing finite-field AC4 audit"
        ));
    }
    Ok(cand)
}

pub(crate) fn resolve_ac4_top_prime(decls: &[&Spanned<TopDecl>]) -> Option<Result<BigInt, String>> {
    let mut found: Option<(BigInt, String)> = None;
    for d in decls {
        if let TopDecl::Const { name, value, .. } = &d.node {
            let upper = name.to_ascii_uppercase();
            if matches!(
                upper.as_str(),
                "FIELD_PRIME" | "ZK_PRIME" | "PRIME_MODULUS" | "MODULUS_P"
            ) {
                let cand = match validate_ac4_prime_expr(&value.node, &format!("const `{name}`")) {
                    Ok(p) => p,
                    Err(e) => return Some(Err(e)),
                };
                if let Some((prev, prev_name)) = &found {
                    if *prev != cand {
                        return Some(Err(format!(
                            "conflicting top-level modulus declarations: const `{prev_name}` = {prev} vs const `{name}` = {cand}"
                        )));
                    }
                } else {
                    found = Some((cand, name.clone()));
                }
            }
        }
    }
    found.map(|(p, _)| Ok(p))
}

pub(crate) fn resolve_ac4_circuit_prime(
    attrs: &[Attr],
    state: &[(String, Spanned<Expr>)],
    public_params: &[Param],
    private_params: &[Param],
    top_prime: Option<&Result<BigInt, String>>,
    default_prime: &BigInt,
) -> Result<BigInt, String> {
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
                record(validate_ac4_prime_expr(&arg.value.node, &label), label)?;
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
            record(validate_ac4_prime_expr(&v.node, &label), label)?;
        }
    }
    for param in public_params.iter().chain(private_params.iter()) {
        if let Some(TypeExpr::Named { path, args }) = &param.ty {
            let is_field = path.iter().any(|s| {
                matches!(
                    s.to_ascii_lowercase().as_str(),
                    "field" | "fp" | "gf" | "zp"
                )
            });
            if is_field {
                for a in args {
                    if let Some(e) = unwrap_ac4_type_arg_expr(a) {
                        record(
                            validate_ac4_prime_expr(&e.node, "Field(...)"),
                            format!("Field({})", param.name),
                        )?;
                    }
                }
            }
        }
    }
    if let Some(Err(err)) = top_prime {
        return Err(err.clone());
    }
    if let Some((p, _)) = declared {
        return Ok(p);
    }
    match top_prime {
        Some(res) => res.clone(),
        None => Ok(default_prime.clone()),
    }
}

fn expr_to_fp_poly(
    expr: &Expr,
    prime: &BigInt,
    ssa_env: &BTreeMap<String, String>,
) -> Option<FpPoly> {
    match expr {
        Expr::Int(n) => Some(FpPoly::constant(BigInt::from(*n), prime.clone())),
        Expr::BigInt(s) => {
            let cleaned = s.replace('_', "");
            let val = if let Some(hex) = cleaned
                .strip_prefix("0x")
                .or_else(|| cleaned.strip_prefix("0X"))
            {
                BigInt::parse_bytes(hex.as_bytes(), 16)?
            } else {
                BigInt::parse_bytes(cleaned.as_bytes(), 10)?
            };
            Some(FpPoly::constant(val, prime.clone()))
        }
        Expr::Ident(name) => {
            let resolved = ssa_env.get(name).unwrap_or(name);
            Some(FpPoly::var(resolved.clone(), prime.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(expr_to_fp_poly(&expr.node, prime, ssa_env)?.neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_fp_poly(&lhs.node, prime, ssa_env)?;
            let r = expr_to_fp_poly(&rhs.node, prime, ssa_env)?;
            match op {
                BinOp::Add => Some(l.add(&r)),
                BinOp::Sub => Some(l.sub(&r)),
                BinOp::Mul => Some(l.mul(&r)),
                BinOp::Pow => {
                    let e = match &rhs.node {
                        Expr::Int(v) if *v >= 0 => u32::try_from(*v).ok()?,
                        Expr::BigInt(_) => u32::try_from(eval_const_bigint_ac4(&rhs.node)?).ok()?,
                        _ => return None,
                    };
                    if e <= 32 || (l.terms.len() <= 1 && e <= 64) {
                        Some(l.pow(e))
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn extract_constraint_expr_polys(
    cond: &Expr,
    prime: &BigInt,
    ssa_env: &BTreeMap<String, String>,
    polys: &mut Vec<FpPoly>,
) -> usize {
    match cond {
        Expr::Bool(true) => 0,
        Expr::Bool(false) => {
            polys.push(FpPoly::constant(BigInt::from(1u32), prime.clone()));
            0
        }
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            extract_constraint_expr_polys(&lhs.node, prime, ssa_env, polys)
                + extract_constraint_expr_polys(&rhs.node, prime, ssa_env, polys)
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime, ssa_env),
                expr_to_fp_poly(&rhs.node, prime, ssa_env),
            ) {
                polys.push(lp.sub(&rp));
                0
            } else {
                1
            }
        }
        Expr::Call { callee, args, .. } => {
            let is_assert = matches!(&callee.node, Expr::Ident(n) if matches!(
                n.to_ascii_lowercase().as_str(),
                "assert" | "require" | "verify"
            ));
            if is_assert && args.len() == 1 {
                extract_constraint_expr_polys(&args[0].value.node, prime, ssa_env, polys)
            } else {
                1
            }
        }
        _ => 1,
    }
}

fn eval_const_bool_ac4(
    expr: &Expr,
    prime: &BigInt,
    ssa_env: &BTreeMap<String, String>,
) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_const_bool_ac4(&inner.node, prime, ssa_env)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (
            eval_const_bool_ac4(&lhs.node, prime, ssa_env),
            eval_const_bool_ac4(&rhs.node, prime, ssa_env),
        ) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match (
            eval_const_bool_ac4(&lhs.node, prime, ssa_env),
            eval_const_bool_ac4(&rhs.node, prime, ssa_env),
        ) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let diff = expr_to_fp_poly(&lhs.node, prime, ssa_env)?
                .sub(&expr_to_fp_poly(&rhs.node, prime, ssa_env)?);
            if diff.is_zero() {
                Some(true)
            } else if diff.is_nonzero_constant() {
                Some(false)
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => {
            let diff = expr_to_fp_poly(&lhs.node, prime, ssa_env)?
                .sub(&expr_to_fp_poly(&rhs.node, prime, ssa_env)?);
            if diff.is_zero() {
                Some(false)
            } else if diff.is_nonzero_constant() {
                Some(true)
            } else {
                None
            }
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            let l = eval_const_bigint_ac4(&lhs.node)?;
            let r = eval_const_bigint_ac4(&rhs.node)?;
            match op {
                BinOp::Lt => Some(l < r),
                BinOp::Le => Some(l <= r),
                BinOp::Gt => Some(l > r),
                BinOp::Ge => Some(l >= r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Extract polynomial constraints from a circuit body using SSA versioning for local
/// reassignments so re-assignments never collapse or self-contradict.
pub(crate) fn extract_circuit_polys(
    stmts: &[Spanned<Stmt>],
    prime: &BigInt,
    polys: &mut Vec<FpPoly>,
    ssa_env: &mut BTreeMap<String, String>,
    ssa_counter: &mut BTreeMap<String, usize>,
    ssa_locals: &mut Vec<String>,
    reserved_names: &BTreeSet<String>,
) -> usize {
    let mut non_poly_stmts = 0usize;
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Expr(cond) => {
                non_poly_stmts += extract_constraint_expr_polys(&cond.node, prime, ssa_env, polys);
            }
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if let Some(vp) = expr_to_fp_poly(&value.node, prime, ssa_env) {
                    let count = ssa_counter.entry(var.clone()).or_insert(0);
                    let lhs_ssa = if *count == 0 && !reserved_names.contains(var) {
                        *count = 1;
                        var.clone()
                    } else {
                        *count += 1;
                        let mut cand = format!("{var}__ssa{}", *count);
                        while reserved_names.contains(&cand) || ssa_locals.contains(&cand) {
                            *count += 1;
                            cand = format!("{var}__ssa{}", *count);
                        }
                        cand
                    };
                    ssa_env.insert(var.clone(), lhs_ssa.clone());
                    ssa_locals.push(lhs_ssa.clone());
                    polys.push(FpPoly::var(lhs_ssa, prime.clone()).sub(&vp));
                } else {
                    non_poly_stmts += 1;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => match eval_const_bool_ac4(&cond.node, prime, ssa_env) {
                Some(true) => {
                    non_poly_stmts += extract_circuit_polys(
                        then_branch,
                        prime,
                        polys,
                        ssa_env,
                        ssa_counter,
                        ssa_locals,
                        reserved_names,
                    );
                }
                Some(false) => {
                    if let Some(eb) = else_branch {
                        non_poly_stmts += extract_circuit_polys(
                            eb,
                            prime,
                            polys,
                            ssa_env,
                            ssa_counter,
                            ssa_locals,
                            reserved_names,
                        );
                    }
                }
                None => non_poly_stmts += 1,
            },
            Stmt::Return(None) => {}
            Stmt::Return(Some(expr)) => match &expr.node {
                Expr::Bool(true) => {}
                Expr::Bool(false) => {
                    polys.push(FpPoly::constant(BigInt::from(1u32), prime.clone()));
                }
                Expr::Binary {
                    op: BinOp::Eq | BinOp::And,
                    ..
                }
                | Expr::Call { .. } => {
                    non_poly_stmts +=
                        extract_constraint_expr_polys(&expr.node, prime, ssa_env, polys);
                }
                _ => non_poly_stmts += 1,
            },
            _ => non_poly_stmts += 1,
        }
    }
    non_poly_stmts
}

pub(crate) fn ac4_type_mentions_vis(ty: &TypeExpr, vis_words: &[&str]) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            vis_words.iter().any(|w| l.contains(w))
        }),
        _ => false,
    }
}

pub(crate) fn collect_ac4_top_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_ac4_top_decls(body, out),
            _ => {}
        }
    }
}
