//! `@roles`-checked PKE argument ordering and symbolic decryption correctness check.

use super::lower::CoreV3Lowerer;
use super::scope::FnDeclRef;
use proofoven_certcheck::core_v3::{prog_well_typed, CoreExpr, CoreStmt, CoreType};
use std::collections::BTreeMap;

/// Bind `(pk, m)` arguments to `encrypt` strictly in positional order, failing closed
/// if explicit `@roles(...)` metadata contradicts positional parameter order (`Kimi:RT-1-37`).
pub(super) fn order_encrypt_args_with_roles(
    encrypt: FnDeclRef<'_>,
    pk_expr: CoreExpr,
    msg_expr: CoreExpr,
    roles: &BTreeMap<String, String>,
) -> Result<Vec<CoreExpr>, String> {
    if encrypt.params.len() != 2 {
        return Err(format!(
            "encrypt expects 2 parameters (pk, m), found {}",
            encrypt.params.len()
        ));
    }
    let p0 = &encrypt.params[0].name;
    let p1 = &encrypt.params[1].name;
    if p0 == p1 {
        return Err(format!("encrypt has duplicate parameter name `{p0}`"));
    }
    let pk_role = roles
        .get("pk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("public_key"));
    let msg_role = roles
        .get("msg")
        .or_else(|| roles.get("m"))
        .or_else(|| roles.get("plaintext"));
    if let Some(r) = pk_role {
        if r != p0 {
            return Err(format!(
                "encrypt @roles(pk=\"{r}\") contradicts positional parameter 0 (`{p0}`)"
            ));
        }
    }
    if let Some(r) = msg_role {
        if r != p1 {
            return Err(format!(
                "encrypt @roles(msg=\"{r}\") contradicts positional parameter 1 (`{p1}`)"
            ));
        }
    }
    Ok(vec![pk_expr, msg_expr])
}

/// Bind `(sk, c)` arguments to `decrypt` strictly in positional order, failing closed
/// if explicit `@roles(...)` metadata contradicts positional parameter order (`Kimi:RT-1-37`).
fn order_decrypt_args_with_roles(
    decrypt: FnDeclRef<'_>,
    sk_expr: CoreExpr,
    ct_expr: CoreExpr,
    roles: &BTreeMap<String, String>,
) -> Result<Vec<CoreExpr>, String> {
    if decrypt.params.len() != 2 {
        return Err(format!(
            "decrypt expects 2 parameters (sk, c), found {}",
            decrypt.params.len()
        ));
    }
    let p0 = &decrypt.params[0].name;
    let p1 = &decrypt.params[1].name;
    if p0 == p1 {
        return Err(format!("decrypt has duplicate parameter name `{p0}`"));
    }
    let sk_role = roles
        .get("sk")
        .or_else(|| roles.get("key"))
        .or_else(|| roles.get("secret_key"));
    let ct_role = roles
        .get("ct")
        .or_else(|| roles.get("c"))
        .or_else(|| roles.get("ciphertext"));
    if let Some(r) = sk_role {
        if r != p0 {
            return Err(format!(
                "decrypt @roles(sk=\"{r}\") contradicts positional parameter 0 (`{p0}`)"
            ));
        }
    }
    if let Some(r) = ct_role {
        if r != p1 {
            return Err(format!(
                "decrypt @roles(ct=\"{r}\") contradicts positional parameter 1 (`{p1}`)"
            ));
        }
    }
    Ok(vec![sk_expr, ct_expr])
}

fn inline_lets_in_core_expr(expr: &CoreExpr, env: &BTreeMap<String, CoreExpr>) -> CoreExpr {
    match expr {
        CoreExpr::Var(v) => env.get(v).cloned().unwrap_or_else(|| expr.clone()),
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => {
            expr.clone()
        }
        CoreExpr::GExp(a) => CoreExpr::GExp(Box::new(inline_lets_in_core_expr(a, env))),
        CoreExpr::GInv(a) => CoreExpr::GInv(Box::new(inline_lets_in_core_expr(a, env))),
        CoreExpr::GMul(a, b) => CoreExpr::GMul(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::GPow(a, b) => CoreExpr::GPow(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::NatAdd(a, b) => CoreExpr::NatAdd(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::NatMul(a, b) => CoreExpr::NatMul(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::Pair(a, b) => CoreExpr::Pair(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::Fst(a) => match inline_lets_in_core_expr(a, env) {
            CoreExpr::Pair(x, _) => *x,
            other => CoreExpr::Fst(Box::new(other)),
        },
        CoreExpr::Snd(a) => match inline_lets_in_core_expr(a, env) {
            CoreExpr::Pair(_, y) => *y,
            other => CoreExpr::Snd(Box::new(other)),
        },
        CoreExpr::Ite(c, t, f) => CoreExpr::Ite(
            Box::new(inline_lets_in_core_expr(c, env)),
            Box::new(inline_lets_in_core_expr(t, env)),
            Box::new(inline_lets_in_core_expr(f, env)),
        ),
        CoreExpr::EqBool(a, b) => CoreExpr::EqBool(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::EqGroup(a, b) => CoreExpr::EqGroup(
            Box::new(inline_lets_in_core_expr(a, env)),
            Box::new(inline_lets_in_core_expr(b, env)),
        ),
        CoreExpr::WrongOp { tag, args } => CoreExpr::WrongOp {
            tag: tag.clone(),
            args: args.iter().map(|a| inline_lets_in_core_expr(a, env)).collect(),
        },
    }
}

fn canonical_scalar_key(expr: &CoreExpr) -> Result<String, String> {
    fn collect_mul_factors(e: &CoreExpr, out: &mut Vec<String>) -> Result<(), String> {
        match e {
            CoreExpr::NatMul(a, b) => {
                collect_mul_factors(a, out)?;
                collect_mul_factors(b, out)?;
                Ok(())
            }
            CoreExpr::Var(v) => {
                out.push(v.clone());
                Ok(())
            }
            CoreExpr::NatLit(n) => {
                out.push(format!("#{n}"));
                Ok(())
            }
            other => Err(format!("non-monomial scalar exponent in decrypt: {other:?}")),
        }
    }
    let mut factors = Vec::new();
    collect_mul_factors(expr, &mut factors)?;
    factors.sort();
    Ok(factors.join("*"))
}

fn collect_group_factors(
    expr: &CoreExpr,
    sign: i32,
    counts: &mut BTreeMap<String, i32>,
) -> Result<(), String> {
    match expr {
        CoreExpr::GMul(a, b) => {
            collect_group_factors(a, sign, counts)?;
            collect_group_factors(b, sign, counts)?;
            Ok(())
        }
        CoreExpr::GInv(a) => collect_group_factors(a, -sign, counts),
        CoreExpr::Var(v) => {
            *counts.entry(format!("var:{v}")).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GGen => {
            *counts.entry("gexp:#1".to_string()).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GExp(e) => {
            let k = canonical_scalar_key(e)?;
            *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
            Ok(())
        }
        CoreExpr::GPow(base, exp) => match base.as_ref() {
            CoreExpr::GGen => {
                let k = canonical_scalar_key(exp)?;
                *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
                Ok(())
            }
            CoreExpr::GExp(inner) => {
                let combined = CoreExpr::NatMul(inner.clone(), exp.clone());
                let k = canonical_scalar_key(&combined)?;
                *counts.entry(format!("gexp:{k}")).or_insert(0) += sign;
                Ok(())
            }
            CoreExpr::GPow(b2, e2) => {
                let flattened = CoreExpr::GPow(
                    b2.clone(),
                    Box::new(CoreExpr::NatMul(e2.clone(), exp.clone())),
                );
                collect_group_factors(&flattened, sign, counts)
            }
            other => Err(format!("unsupported GPow base in decrypt: {other:?}")),
        },
        other => Err(format!("unsupported group expression in decrypt: {other:?}")),
    }
}

/// AUD-KRN-05 / DEEP-KRN-08: Verify PKE `decrypt(sk, encrypt(pk, m)) == m` algebraically
/// so schemes with broken/keyless `decrypt` (e.g. `return c2`, `return sk`, or `const sk = 7`)
/// fail closed instead of baking `✓ BAKED`.
pub(super) fn verify_pke_decrypt_correctness(
    group_name: &str,
    keygen: FnDeclRef<'_>,
    encrypt: FnDeclRef<'_>,
    decrypt: FnDeclRef<'_>,
    encrypt_roles: &BTreeMap<String, String>,
    decrypt_roles: &BTreeMap<String, String>,
) -> Result<(), String> {
    let mut lowerer = CoreV3Lowerer::new(group_name.to_string());
    let m_var = lowerer.alloc_name("__pke_test_msg");
    lowerer.env_types.bind(m_var.clone(), CoreType::Group);
    let m_expr = CoreExpr::Var(m_var.clone());

    let kg_ret = lowerer.inline_pure_fn(keygen, Vec::new(), None, false, false)?;
    let pk_expr = CoreExpr::Fst(Box::new(kg_ret.clone()));
    let sk_expr = CoreExpr::Snd(Box::new(kg_ret));
    let enc_args = order_encrypt_args_with_roles(encrypt, pk_expr, m_expr, encrypt_roles)?;
    let ct_expr = lowerer.inline_pure_fn(encrypt, enc_args, None, false, false)?;
    let dec_args = order_decrypt_args_with_roles(decrypt, sk_expr, ct_expr, decrypt_roles)?;
    let dec_ret = lowerer.inline_pure_fn(decrypt, dec_args, None, false, false)?;

    // Reject any WrongOp (including unbound identifiers like `const sk = 7`).
    // Bind `m_var` as a fresh group element in `check_prog` so `prog_well_typed`
    // sees its `CoreType::Group` declaration without touching `let_env`.
    let m_seed = format!("{m_var}_seed");
    let mut check_prog = vec![
        CoreStmt::SampleScalar { var: m_seed.clone() },
        CoreStmt::LetBind {
            var: m_var.clone(),
            expr: CoreExpr::GExp(Box::new(CoreExpr::Var(m_seed))),
        },
    ];
    check_prog.extend(lowerer.stmts.iter().cloned());
    check_prog.push(CoreStmt::ReturnBool {
        expr: CoreExpr::EqGroup(Box::new(dec_ret.clone()), Box::new(CoreExpr::Var(m_var.clone()))),
    });
    if let Err(err) = prog_well_typed(&check_prog) {
        return Err(format!("PKE decrypt failed CoreV3 type/scope check: {err}"));
    }

    let mut let_env = BTreeMap::new();
    for s in &lowerer.stmts {
        if let CoreStmt::LetBind { var, expr } = s {
            let resolved = inline_lets_in_core_expr(expr, &let_env);
            let_env.insert(var.clone(), resolved);
        }
    }
    let resolved_dec = inline_lets_in_core_expr(&dec_ret, &let_env);

    let mut counts: BTreeMap<String, i32> = BTreeMap::new();
    collect_group_factors(&resolved_dec, 1, &mut counts)
        .map_err(|e| format!("PKE decrypt correctness check failed: {e}"))?;
    counts.retain(|_, v| *v != 0);

    let expected_key = format!("var:{m_var}");
    if counts.len() != 1 || counts.get(&expected_key) != Some(&1) {
        return Err(format!(
            "PKE decrypt does not algebraically recover plaintext `m` (residual group factors: {counts:?})"
        ));
    }
    Ok(())
}
