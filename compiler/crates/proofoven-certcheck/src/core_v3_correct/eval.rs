//! Exact resource-bounded interpreter mirroring `evalExpr` / `evalMethod` / `evalPre`.

use super::types::{CCMethod, CExpr, CVal, MAX_CORRECT_LIST_LEN};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::collections::BTreeMap;

// ============================================================================
// 2. Exact Interpreter (mirror of evalExpr / evalMethod / evalPre)
// ============================================================================

type Env = BTreeMap<String, CVal>;

fn env_set(mut env: Env, k: &str, v: CVal) -> Env {
    env.insert(k.to_string(), v);
    env
}
fn env_get(env: &Env, k: &str) -> CVal {
    env.get(k).cloned().unwrap_or(CVal::Err)
}
fn bind_params(params: &[String], args: &[CVal], mut env: Env) -> Env {
    for (p, a) in params.iter().zip(args.iter()) {
        env.insert(p.clone(), a.clone());
    }
    env
}
/// Resource-bounded exact evaluator returning `Err(...)` (distinct from `CVal::Err`!)
/// whenever an execution resource limit (e.g. `MapRange` / list length exceeding
/// `MAX_CORRECT_LIST_LEN`) is hit (`W1-P2-03`).
///
/// Propagating `Err` prevents `CExpr::Eq(MapRange("i", NatLit(10001), ...), CExpr::Err)`
/// from ever observing a forged `CVal::Err` and evaluating to `Bool(true)`.
pub fn eval_c_expr_checked(env: &Env, expr: &CExpr) -> Result<CVal, String> {
    match expr {
        CExpr::Var(name) => Ok(env_get(env, name)),
        CExpr::NatLit(n) => Ok(CVal::Nat(BigUint::from(*n))),
        CExpr::BoolLit(b) => Ok(CVal::Bool(*b)),
        CExpr::Pair(a, b) => Ok(CVal::Pair(
            Box::new(eval_c_expr_checked(env, a)?),
            Box::new(eval_c_expr_checked(env, b)?),
        )),
        CExpr::Fst(e) => match eval_c_expr_checked(env, e)? {
            CVal::Pair(x, _) => Ok(*x),
            _ => Ok(CVal::Err),
        },
        CExpr::Snd(e) => match eval_c_expr_checked(env, e)? {
            CVal::Pair(_, y) => Ok(*y),
            _ => Ok(CVal::Err),
        },
        CExpr::ListNil => Ok(CVal::List(Vec::new())),
        CExpr::ListCons(h, t) => {
            let hv = eval_c_expr_checked(env, h)?;
            match eval_c_expr_checked(env, t)? {
                CVal::List(mut xs) => {
                    if xs.len() as u64 >= MAX_CORRECT_LIST_LEN {
                        return Err(format!(
                            "ListCons resulting length exceeds MAX_CORRECT_LIST_LEN ({})",
                            MAX_CORRECT_LIST_LEN
                        ));
                    }
                    xs.insert(0, hv);
                    Ok(CVal::List(xs))
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::MapList { var, list, body } => match eval_c_expr_checked(env, list)? {
            CVal::List(xs) => {
                if xs.len() as u64 > MAX_CORRECT_LIST_LEN {
                    return Err(format!(
                        "MapList length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                        xs.len(),
                        MAX_CORRECT_LIST_LEN
                    ));
                }
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(eval_c_expr_checked(&env_set(env.clone(), var, x), body)?);
                }
                Ok(CVal::List(out))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::MapRange { var, bound, body } => match eval_c_expr_checked(env, bound)? {
            // AUD-COR-44 / W1-P2-03: Exceeding MAX_CORRECT_LIST_LEN MUST reject verification
            // via hard Err, NEVER collapse into CVal::Err (which Eq(..., Err) could observe!).
            CVal::Nat(n) => match n.to_u64() {
                Some(len) if len <= MAX_CORRECT_LIST_LEN => {
                    let mut out = Vec::with_capacity(len as usize);
                    for i in 0..len {
                        let e1 = env_set(env.clone(), var, CVal::Nat(BigUint::from(i)));
                        out.push(eval_c_expr_checked(&e1, body)?);
                    }
                    Ok(CVal::List(out))
                }
                _ => Err(format!(
                    "MapRange bound {} exceeds MAX_CORRECT_LIST_LEN ({})",
                    n, MAX_CORRECT_LIST_LEN
                )),
            },
            _ => Ok(CVal::Err),
        },
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => match (
            eval_c_expr_checked(env, list_a)?,
            eval_c_expr_checked(env, list_b)?,
        ) {
            (CVal::List(xs), CVal::List(ys)) => {
                let len = xs.len().min(ys.len());
                if len as u64 > MAX_CORRECT_LIST_LEN {
                    return Err(format!(
                        "ZipMap length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                        len, MAX_CORRECT_LIST_LEN
                    ));
                }
                let mut out = Vec::with_capacity(len);
                for (a, b) in xs.into_iter().zip(ys.into_iter()) {
                    let e1 = env_set(env.clone(), var_a, a);
                    let e2 = env_set(e1, var_b, b);
                    out.push(eval_c_expr_checked(&e2, body)?);
                }
                Ok(CVal::List(out))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Len(e) => match eval_c_expr_checked(env, e)? {
            CVal::List(xs) => Ok(CVal::Nat(BigUint::from(xs.len()))),
            _ => Ok(CVal::Err),
        },
        CExpr::Index(e, i) => match (eval_c_expr_checked(env, e)?, eval_c_expr_checked(env, i)?) {
            (CVal::List(xs), CVal::Nat(idx)) => Ok(idx
                .to_usize()
                .and_then(|u| xs.get(u).cloned())
                .unwrap_or(CVal::Err)),
            _ => Ok(CVal::Err),
        },
        CExpr::Add(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x + y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Sub(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if x >= y {
                    Ok(CVal::Nat(x - y))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Mul(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x * y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Mod(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => {
                if y.is_zero() {
                    Ok(CVal::Err)
                } else {
                    Ok(CVal::Nat(x % y))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Xor(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x ^ y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BitAnd(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x & y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BitOr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Nat(x | y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Shl(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            // RT-W1-6: Exact 128-bit masked shift-left matching `CoreV3Correct.lean:225-228` 1-to-1.
            (CVal::Nat(x), CVal::Nat(y)) => {
                if let Some(s) = y.to_usize()
                    && s < 128
                {
                    let mask = (BigUint::one() << 128usize) - BigUint::one();
                    Ok(CVal::Nat((x << s) & mask))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Shr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            // RT-W1-6: Exact 128-bit masked shift-right matching `CoreV3Correct.lean:230-233` 1-to-1.
            (CVal::Nat(x), CVal::Nat(y)) => {
                if let Some(s) = y.to_usize()
                    && s < 128
                {
                    let mask = (BigUint::one() << 128usize) - BigUint::one();
                    Ok(CVal::Nat((x & mask) >> s))
                } else {
                    Ok(CVal::Nat(BigUint::zero()))
                }
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Eq(a, b) => {
            let va = eval_c_expr_checked(env, a)?;
            let vb = eval_c_expr_checked(env, b)?;
            Ok(CVal::Bool(va == vb))
        }
        CExpr::Lt(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Bool(x < y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Le(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Nat(x), CVal::Nat(y)) => Ok(CVal::Bool(x <= y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BNot(e) => match eval_c_expr_checked(env, e)? {
            CVal::Bool(b) => Ok(CVal::Bool(!b)),
            _ => Ok(CVal::Err),
        },
        CExpr::BAnd(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Bool(x), CVal::Bool(y)) => Ok(CVal::Bool(x && y)),
            _ => Ok(CVal::Err),
        },
        CExpr::BOr(a, b) => match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
            (CVal::Bool(x), CVal::Bool(y)) => Ok(CVal::Bool(x || y)),
            _ => Ok(CVal::Err),
        },
        CExpr::Ite(c, t, f) => match eval_c_expr_checked(env, c)? {
            CVal::Bool(true) => eval_c_expr_checked(env, t),
            CVal::Bool(false) => eval_c_expr_checked(env, f),
            _ => Ok(CVal::Err),
        },
        CExpr::LetIn { name, value, body } => {
            let v = eval_c_expr_checked(env, value)?;
            eval_c_expr_checked(&env_set(env.clone(), name, v), body)
        }
        CExpr::ModAdd(a, b, q) => {
            match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
                (CVal::Nat(x), CVal::Nat(y)) => {
                    if *q == 0 {
                        Ok(CVal::Err)
                    } else {
                        let qb = BigUint::from(*q);
                        Ok(CVal::Nat((x + y) % qb))
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::ModSub(a, b, q) => {
            match (eval_c_expr_checked(env, a)?, eval_c_expr_checked(env, b)?) {
                (CVal::Nat(x), CVal::Nat(y)) => {
                    if *q == 0 {
                        Ok(CVal::Err)
                    } else {
                        let qb = BigUint::from(*q);
                        let ym = y % &qb;
                        Ok(CVal::Nat((x + &qb - ym) % qb))
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::NatList(xs) => {
            if xs.len() as u64 > MAX_CORRECT_LIST_LEN {
                return Err(format!(
                    "NatList length {} exceeds MAX_CORRECT_LIST_LEN ({})",
                    xs.len(),
                    MAX_CORRECT_LIST_LEN
                ));
            }
            Ok(CVal::List(
                xs.iter().map(|&n| CVal::Nat(BigUint::from(n))).collect(),
            ))
        }
        CExpr::RotList { left, list, amount } => {
            match (
                eval_c_expr_checked(env, list)?,
                eval_c_expr_checked(env, amount)?,
            ) {
                (CVal::List(xs), CVal::Nat(k)) => {
                    if xs.len() <= 1 {
                        Ok(CVal::List(xs))
                    } else {
                        let len = BigUint::from(xs.len());
                        let rem = (k % len).to_usize().unwrap_or(0);
                        if *left {
                            let mut out = xs[rem..].to_vec();
                            out.extend_from_slice(&xs[..rem]);
                            Ok(CVal::List(out))
                        } else {
                            let n = xs.len() - rem;
                            let mut out = xs[n..].to_vec();
                            out.extend_from_slice(&xs[..n]);
                            Ok(CVal::List(out))
                        }
                    }
                }
                _ => Ok(CVal::Err),
            }
        }
        CExpr::ReverseList(e) => match eval_c_expr_checked(env, e)? {
            CVal::List(mut xs) => {
                xs.reverse();
                Ok(CVal::List(xs))
            }
            _ => Ok(CVal::Err),
        },
        CExpr::Err => Ok(CVal::Err),
    }
}

pub fn eval_c_expr(env: &Env, expr: &CExpr) -> CVal {
    eval_c_expr_checked(env, expr).unwrap_or(CVal::Err)
}

pub fn eval_c_method_checked(m: &CCMethod, args: &[CVal]) -> Result<CVal, String> {
    let env = bind_params(&m.params, args, Env::new());
    eval_c_expr_checked(&env, &m.body)
}

pub fn eval_c_method(m: &CCMethod, args: &[CVal]) -> CVal {
    eval_c_method_checked(m, args).unwrap_or(CVal::Err)
}

pub fn eval_c_pre_checked(m: &CCMethod, args: &[CVal]) -> Result<bool, String> {
    match &m.precondition {
        None => Ok(true),
        Some(e) => {
            let env = bind_params(&m.params, args, Env::new());
            Ok(eval_c_expr_checked(&env, e)? == CVal::Bool(true))
        }
    }
}

pub fn eval_c_pre(m: &CCMethod, args: &[CVal]) -> bool {
    eval_c_pre_checked(m, args).unwrap_or(false)
}
