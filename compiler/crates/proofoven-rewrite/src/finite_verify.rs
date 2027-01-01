use crate::lang::{parse_dist_token, parse_expr, root_id, CryptoLang, DomainSize, DomainType};
use egg::{Id, RecExpr};
use std::collections::BTreeMap;

/// Finite discrete semantic domain for exhaustive exact distribution verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FiniteDomain {
    /// Fixed-width bitvectors `Bits(width)` with `2^width` elements (`xor`, `and`, `or`, `add` mod `2^w`).
    Bits(u32),
    /// Modular ring / cyclic group exponent space `Z_q` (`add`, `sub`, `mul` mod `q`; group order `q`).
    Zq(u64),
}

impl FiniteDomain {
    pub fn modulus(self) -> u64 {
        match self {
            FiniteDomain::Bits(w) => 1u64.checked_shl(w).unwrap_or(u64::MAX),
            FiniteDomain::Zq(q) => q,
        }
    }
}

/// Concrete finite runtime value produced by exact distributional evaluation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Val {
    Int(u64),
    /// Cyclic group element represented canonically by its discrete log in `[0, q)`.
    Grp(u64),
    Pair(Box<Val>, Box<Val>),
    Tag(String),
}

/// Exact discrete probability distribution represented as integer weights summing to `total > 0`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactDist {
    pub weights: BTreeMap<Val, u128>,
    pub total: u128,
}

impl ExactDist {
    pub fn point(v: Val) -> Self {
        let mut weights = BTreeMap::new();
        weights.insert(v, 1);
        Self { weights, total: 1 }
    }

    pub fn is_zero_tvd(&self, other: &ExactDist) -> bool {
        checked_tvd(self, other).is_some_and(|(num, _)| num == 0)
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn abs_diff_u128(a: u128, b: u128) -> u128 {
    a.abs_diff(b)
}

fn checked_tvd(p: &ExactDist, q: &ExactDist) -> Option<(u128, u128)> {
    if p.total == 0 || q.total == 0 {
        return None;
    }
    let g = gcd_u128(p.total, q.total);
    let scale_p = q.total / g;
    let scale_q = p.total / g;
    let common_denom = p.total.checked_mul(scale_p)?;

    let mut l1_num: u128 = 0;
    for (val, wp) in &p.weights {
        let wq = q.weights.get(val).copied().unwrap_or(0);
        let sp = wp.checked_mul(scale_p)?;
        let sq = wq.checked_mul(scale_q)?;
        l1_num = l1_num.checked_add(abs_diff_u128(sp, sq))?;
    }
    for (val, wq) in &q.weights {
        if !p.weights.contains_key(val) {
            let sq = wq.checked_mul(scale_q)?;
            l1_num = l1_num.checked_add(sq)?;
        }
    }

    let denom = common_denom.checked_mul(2)?;
    let red = gcd_u128(l1_num, denom);
    if red == 0 {
        Some((0, 1))
    } else {
        Some((l1_num / red, denom / red))
    }
}

/// Exact rational Total Variation Distance `TVD(p, q) = (1/2) * sum_x |p(x) - q(x)|`
/// returned as a reduced fraction `(numerator, denominator)`. Zero floating-point error.
/// Fails closed to `(1, 1)` on overflow or zero total mass.
pub fn tvd(p: &ExactDist, q: &ExactDist) -> (u128, u128) {
    checked_tvd(p, q).unwrap_or((1, 1))
}

/// Exhaustively evaluate the exact discrete probability distribution of a `CryptoLang` s-expression.
pub fn eval_dist(
    expr_str: &str,
    domain: FiniteDomain,
    env: &BTreeMap<String, Val>,
) -> Result<ExactDist, String> {
    let expr = parse_expr(expr_str)?;
    if let FiniteDomain::Bits(w) = domain {
        if w == 0 || w > 6 {
            return Err(format!(
                "finite domain Bits({w}) out of supported range 1..=6"
            ));
        }
    }
    let q = domain.modulus();
    if q == 0 || q > 64 {
        return Err(format!("finite domain modulus {q} out of supported range 1..=64"));
    }
    eval_node(&expr, root_id(&expr), domain, env)
}

/// Compute exact rational `TVD(eval_dist(lhs), eval_dist(rhs))` on a finite domain and variable assignment.
pub fn verify_equiv_finite(
    lhs: &str,
    rhs: &str,
    domain: FiniteDomain,
    env: &BTreeMap<String, Val>,
) -> Result<(u128, u128), String> {
    let dl = eval_dist(lhs, domain, env)?;
    let dr = eval_dist(rhs, domain, env)?;
    checked_tvd(&dl, &dr).ok_or_else(|| "TVD rational overflow or zero total mass".to_string())
}

fn combine_binary<F>(
    expr: &RecExpr<CryptoLang>,
    a: Id,
    b: Id,
    domain: FiniteDomain,
    env: &BTreeMap<String, Val>,
    op: F,
) -> Result<ExactDist, String>
where
    F: Fn(&Val, &Val) -> Result<Val, String>,
{
    let da = eval_node(expr, a, domain, env)?;
    let db = eval_node(expr, b, domain, env)?;
    let total = da
        .total
        .checked_mul(db.total)
        .ok_or_else(|| "product distribution denominator overflow".to_string())?;
    let mut weights = BTreeMap::new();
    for (va, wa) in &da.weights {
        for (vb, wb) in &db.weights {
            let v = op(va, vb)?;
            let w = wa
                .checked_mul(*wb)
                .ok_or_else(|| "product distribution weight overflow".to_string())?;
            *weights.entry(v).or_insert(0) += w;
        }
    }
    Ok(ExactDist { weights, total })
}

fn map_unary<F>(
    expr: &RecExpr<CryptoLang>,
    a: Id,
    domain: FiniteDomain,
    env: &BTreeMap<String, Val>,
    op: F,
) -> Result<ExactDist, String>
where
    F: Fn(&Val) -> Result<Val, String>,
{
    let da = eval_node(expr, a, domain, env)?;
    let mut weights = BTreeMap::new();
    for (va, wa) in &da.weights {
        let v = op(va)?;
        *weights.entry(v).or_insert(0) += *wa;
    }
    Ok(ExactDist {
        weights,
        total: da.total,
    })
}

fn as_int(v: &Val, q: u64) -> Result<u64, String> {
    match v {
        Val::Int(x) => Ok(x % q),
        other => Err(format!("expected Int value, got {other:?}")),
    }
}

fn as_grp(v: &Val, q: u64) -> Result<u64, String> {
    match v {
        Val::Grp(x) => Ok(x % q),
        other => Err(format!("expected Grp value, got {other:?}")),
    }
}

fn finite_ro_eval(tag: &Val, x: &Val, q: u64) -> u64 {
    let payload = format!("{tag:?}|{x:?}|{q}");
    let hash = blake3::hash(payload.as_bytes());
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&hash.as_bytes()[..8]);
    u64::from_le_bytes(bytes) % q
}

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    if m == 1 {
        return 0;
    }
    let mut acc = 1u64;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    acc
}

fn eval_node(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    domain: FiniteDomain,
    env: &BTreeMap<String, Val>,
) -> Result<ExactDist, String> {
    let q = domain.modulus();
    match &expr[id] {
        CryptoLang::Zero => Ok(ExactDist::point(Val::Int(0))),
        CryptoLang::One => Ok(ExactDist::point(Val::Int(1 % q))),
        CryptoLang::Const(c) => {
            let v = c.rem_euclid(q as i64) as u64;
            Ok(ExactDist::point(Val::Int(v)))
        }
        CryptoLang::Gen => Ok(ExactDist::point(Val::Grp(1 % q))),
        CryptoLang::GId => Ok(ExactDist::point(Val::Grp(0))),
        CryptoLang::Symbol(sym) => {
            if let Some(val) = env.get(sym.as_str()) {
                Ok(ExactDist::point(val.clone()))
            } else if let Some(dom) = parse_dist_token(sym.as_str()) {
                eval_typed_dist_token(dom, q)
            } else {
                Ok(ExactDist::point(Val::Tag(sym.as_str().to_string())))
            }
        }
        CryptoLang::Xor([a, b]) => {
            if matches!(domain, FiniteDomain::Zq(m) if !m.is_power_of_two()) {
                return Err(format!(
                    "bitwise xor is not associative on non-power-of-2 modulus {q}"
                ));
            }
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? ^ as_int(y, q)?) % q))
            })
        }
        CryptoLang::And([a, b]) => {
            if matches!(domain, FiniteDomain::Zq(m) if !m.is_power_of_two()) {
                return Err(format!(
                    "bitwise and is not sound on non-power-of-2 modulus {q}"
                ));
            }
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? & as_int(y, q)?) % q))
            })
        }
        CryptoLang::Or([a, b]) => {
            if matches!(domain, FiniteDomain::Zq(m) if !m.is_power_of_two()) {
                return Err(format!(
                    "bitwise or is not sound on non-power-of-2 modulus {q}"
                ));
            }
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? | as_int(y, q)?) % q))
            })
        }
        CryptoLang::Add([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? + as_int(y, q)?) % q))
            })
        }
        CryptoLang::Sub([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? + q - as_int(y, q)?) % q))
            })
        }
        CryptoLang::Mul([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int((as_int(x, q)? * as_int(y, q)?) % q))
            })
        }
        CryptoLang::Pow([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Int(mod_pow(as_int(x, q)?, as_int(y, q)?, q)))
            })
        }
        CryptoLang::Mod([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                let d = as_int(y, q)?;
                if d == 0 {
                    return Err("division by zero in mod".to_string());
                }
                Ok(Val::Int(as_int(x, q)? % d))
            })
        }
        CryptoLang::Neg(a) => map_unary(expr, *a, domain, env, |x| {
            Ok(Val::Int((q - as_int(x, q)?) % q))
        }),
        CryptoLang::Inv(a) => map_unary(expr, *a, domain, env, |x| {
            let v = as_int(x, q)?;
            for cand in 1..q {
                if (v * cand) % q == 1 % q {
                    return Ok(Val::Int(cand));
                }
            }
            Err(format!("no multiplicative inverse for {v} mod {q}"))
        }),
        CryptoLang::GExp([base, exp]) => {
            combine_binary(expr, *base, *exp, domain, env, |g, e| {
                Ok(Val::Grp((as_grp(g, q)? * as_int(e, q)?) % q))
            })
        }
        CryptoLang::GMul([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Grp((as_grp(x, q)? + as_grp(y, q)?) % q))
            })
        }
        CryptoLang::GInv(a) => map_unary(expr, *a, domain, env, |x| {
            Ok(Val::Grp((q - as_grp(x, q)?) % q))
        }),
        CryptoLang::Pair([a, b]) => {
            combine_binary(expr, *a, *b, domain, env, |x, y| {
                Ok(Val::Pair(Box::new(x.clone()), Box::new(y.clone())))
            })
        }
        CryptoLang::Uniform | CryptoLang::UniformZq => {
            let mut weights = BTreeMap::new();
            for v in 0..q {
                weights.insert(Val::Int(v), 1);
            }
            Ok(ExactDist {
                weights,
                total: q as u128,
            })
        }
        CryptoLang::UniformZqStar => eval_zqstar_dist(q),
        CryptoLang::Sample([var, dist, body]) => {
            let CryptoLang::Symbol(binder) = expr[*var] else {
                return Err("sample binder must be a symbol".to_string());
            };
            let d = eval_node(expr, *dist, domain, env)?;
            let mut merged_weights = BTreeMap::new();
            let mut branches = Vec::new();
            for (val, w) in &d.weights {
                let mut inner_env = env.clone();
                inner_env.insert(binder.as_str().to_string(), val.clone());
                let body_dist = eval_node(expr, *body, domain, &inner_env)?;
                branches.push((*w, body_dist));
            }
            // Compute common denominator across branches.
            let mut lcm_body = 1u128;
            for (_, bd) in &branches {
                let g = gcd_u128(lcm_body, bd.total);
                lcm_body = lcm_body
                    .checked_mul(bd.total / g)
                    .ok_or_else(|| "sample branch denominator overflow".to_string())?;
            }
            for (w, bd) in branches {
                let scale = lcm_body / bd.total;
                for (out_val, bw) in bd.weights {
                    let contrib = w
                        .checked_mul(bw)
                        .and_then(|x| x.checked_mul(scale))
                        .ok_or_else(|| "sample weight overflow".to_string())?;
                    *merged_weights.entry(out_val).or_insert(0) += contrib;
                }
            }
            let tot = d
                .total
                .checked_mul(lcm_body)
                .ok_or_else(|| "sample total denominator overflow".to_string())?;
            Ok(ExactDist {
                weights: merged_weights,
                total: tot,
            })
        }
        CryptoLang::DeadSample(body) => eval_node(expr, *body, domain, env),
        CryptoLang::RO([tag, x])
        | CryptoLang::LazyRO([tag, x])
        | CryptoLang::EagerRO([tag, x])
        | CryptoLang::Presample([tag, x]) => {
            combine_binary(expr, *tag, *x, domain, env, |t, v| {
                Ok(Val::Int(finite_ro_eval(t, v, q)))
            })
        }
        CryptoLang::IndepRO([t1, t2]) => {
            combine_binary(expr, *t1, *t2, domain, env, |a, b| {
                let mut pair = [a.clone(), b.clone()];
                pair.sort();
                Ok(Val::Pair(Box::new(pair[0].clone()), Box::new(pair[1].clone())))
            })
        }
        other => Err(format!("finite evaluator does not directly evaluate operator '{other}'")),
    }
}

fn eval_zqstar_dist(q: u64) -> Result<ExactDist, String> {
    if q < 2 || q > 64 {
        return Err(format!("ZqStar modulus {q} out of supported range 2..=64"));
    }
    let mut weights = BTreeMap::new();
    for v in 1..q {
        if gcd_u128(v as u128, q as u128) == 1 {
            weights.insert(Val::Int(v), 1);
        }
    }
    let total = weights.len() as u128;
    if total == 0 {
        return Err(format!("ZqStar({q}) has empty multiplicative unit group"));
    }
    Ok(ExactDist { weights, total })
}

fn eval_typed_dist_token(dom: DomainType, ambient_q: u64) -> Result<ExactDist, String> {
    match dom {
        DomainType::BitVec(w) => {
            let DomainSize::Concrete(w) = w else {
                return Err(format!(
                    "typed distribution $bits${w} is symbolic and cannot be finitely evaluated"
                ));
            };
            if w == 0 || w > 6 {
                return Err(format!(
                    "typed distribution $bits${w} out of finite supported range 1..=6"
                ));
            }
            let m = 1u64 << w;
            let mut weights = BTreeMap::new();
            for v in 0..m {
                weights.insert(Val::Int(v), 1);
            }
            Ok(ExactDist {
                weights,
                total: m as u128,
            })
        }
        DomainType::ZMod(q) => {
            let DomainSize::Concrete(q) = q else {
                return Err(format!(
                    "typed distribution $zq${q} is symbolic and cannot be finitely evaluated"
                ));
            };
            let eff_q = if q == 0 { ambient_q } else { q };
            if eff_q == 0 || eff_q > 64 {
                return Err(format!(
                    "typed distribution $zq${q} out of finite supported range 1..=64"
                ));
            }
            let mut weights = BTreeMap::new();
            for v in 0..eff_q {
                weights.insert(Val::Int(v), 1);
            }
            Ok(ExactDist {
                weights,
                total: eff_q as u128,
            })
        }
        DomainType::ZqStar(q) => {
            let DomainSize::Concrete(q) = q else {
                return Err(format!(
                    "typed distribution $zqstar${q} is symbolic and cannot be finitely evaluated"
                ));
            };
            let eff_q = if q == 0 { ambient_q } else { q };
            eval_zqstar_dist(eff_q)
        }
    }
}
