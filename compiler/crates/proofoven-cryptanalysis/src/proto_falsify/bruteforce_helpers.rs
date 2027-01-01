use proofoven_eval::{EvalSession, Value};
use proofoven_ir::type_canon::{CanonType, ModSpec, types_compatible};

use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, ProbeRng, call_fn_with_budget};
use super::keyspace::{KeySpaceInfo, key_value_from_index, keyspace_from_canon};

fn param_is_msg_like(canon: &CanonType) -> bool {
    matches!(
        canon,
        CanonType::Array(_, _)
            | CanonType::Bytes
            | CanonType::Str
            | CanonType::Tuple(_)
    )
}

pub(super) fn resolve_key_msg_indices(cand: &CandidateFn<'_>) -> Option<(Option<usize>, usize)> {
    let n = cand.params.len();
    if n == 0 {
        return None;
    }
    let find_name = |wanted: &str| cand.params.iter().position(|p| p.name == wanted);
    let mut key_idx: Option<usize> = None;
    if let Some(sc) = &cand.scheme {
        if let Some(kname) = &sc.roles_key {
            key_idx = find_name(kname);
        }
        if key_idx.is_none() {
            if let Some(kg) = &sc.keygen_ret {
                let matches: Vec<usize> = cand
                    .param_canons
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| *p == kg || (types_compatible(p, kg) && !matches!(p, CanonType::Any)))
                    .map(|(i, _)| i)
                    .collect();
                if matches.len() == 1 {
                    key_idx = Some(matches[0]);
                }
            }
        }
    }
    // Never gate or select key slots by parameter spelling (`DEEP-AUX-09`).
    if key_idx.is_none() && n == 2 {
        let m0 = param_is_msg_like(&cand.param_canons[0]);
        let m1 = param_is_msg_like(&cand.param_canons[1]);
        if m0 && !m1 {
            key_idx = Some(1);
        } else if m1 && !m0 {
            key_idx = Some(0);
        } else {
            // Conventional `(msg, key)` ordering for ambiguous scalar pairs.
            key_idx = Some(1);
        }
    }
    if key_idx.is_none() && n == 1 {
        key_idx = None;
    }
    // Pick message index.
    let mut msg_idx: Option<usize> = None;
    if let Some(sc) = &cand.scheme {
        if let Some(mname) = &sc.roles_msg {
            if let Some(i) = find_name(mname) {
                if Some(i) != key_idx {
                    msg_idx = Some(i);
                }
            }
        }
    }
    if msg_idx.is_none() {
        if let Some(k) = key_idx {
            if n == 2 {
                msg_idx = Some(1 - k);
            } else {
                msg_idx = (0..n)
                    .find(|&i| i != k && param_is_msg_like(&cand.param_canons[i]))
                    .or_else(|| (0..n).find(|&i| i != k));
            }
        } else if n == 1 {
            msg_idx = Some(0);
        } else {
            msg_idx = (0..n)
                .find(|&i| param_is_msg_like(&cand.param_canons[i]))
                .or(Some(0));
        }
    }
    let msg_idx = msg_idx?;
    if let Some(k) = key_idx
        && k == msg_idx
    {
        return None;
    }
    if let Some(k) = key_idx {
        if k >= n {
            return None;
        }
    }
    Some((key_idx, msg_idx))
}

pub(super) fn candidate_keyspace(
    cand: &CandidateFn<'_>,
    key_idx: Option<usize>,
) -> Option<KeySpaceInfo> {
    if let Some(sc) = &cand.scheme {
        if let Some(kg) = &sc.keygen_ret
            && !matches!(kg, CanonType::Any)
            && let Some(ks) = keyspace_from_canon(kg)
        {
            return Some(ks);
        }
    }
    let k = key_idx?;
    keyspace_from_canon(cand.param_canons.get(k)?)
}

pub(super) fn make_ordered_args(
    n: usize,
    msg_idx: usize,
    key_idx: Option<usize>,
    msg_val: Value,
    key_val: Option<Value>,
) -> Option<Vec<Value>> {
    let mut args: Vec<Option<Value>> = vec![None; n];
    if msg_idx >= n {
        return None;
    }
    args[msg_idx] = Some(msg_val);
    if let Some(k) = key_idx {
        if k >= n || k == msg_idx {
            return None;
        }
        args[k] = Some(key_val?);
    }
    let mut out = Vec::with_capacity(n);
    for a in args {
        out.push(a?);
    }
    Some(out)
}

pub(super) fn is_bare_scalar_zmod_helper(
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: Option<usize>,
) -> bool {
    if cand.scheme.is_some() {
        return false;
    }
    let msg_is_zmod = matches!(
        cand.param_canons.get(msg_idx),
        Some(CanonType::ZMod(_) | CanonType::Field(_))
    );
    if !msg_is_zmod {
        return false;
    }
    key_idx.is_some_and(|k| {
        matches!(
            cand.param_canons.get(k),
            Some(CanonType::ZMod(_) | CanonType::Field(_))
        )
    })
}

fn value_xor_elem(a: &Value, b: &Value) -> Option<Value> {
    match (a, b) {
        (Value::Byte(x), Value::Byte(y)) => Some(Value::Byte(x ^ y)),
        (Value::Int(x), Value::Int(y)) if *x >= 0 && *y >= 0 => Some(Value::Int(x ^ y)),
        (Value::Byte(x), Value::Int(y)) | (Value::Int(y), Value::Byte(x)) if *y >= 0 => {
            Some(Value::Int((*x as i128) ^ y))
        }
        (Value::Bytes(x), Value::Bytes(y)) if x.len() == y.len() => {
            Some(Value::Bytes(x.iter().zip(y).map(|(a, b)| a ^ b).collect()))
        }
        _ => None,
    }
}

fn value_add_in_canon(a: &Value, b: &Value, canon: &CanonType) -> Option<Value> {
    match (a, b) {
        (Value::Byte(x), Value::Byte(y)) => Some(Value::Byte(x.wrapping_add(*y))),
        (Value::Int(x), Value::Int(y)) => match canon {
            CanonType::Byte | CanonType::Bits(Some(8)) => {
                Some(Value::Byte((*x as u8).wrapping_add(*y as u8)))
            }
            CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 0 && *w < 127 => {
                let mask = (1i128 << w) - 1;
                Some(Value::Int(x.wrapping_add(*y) & mask))
            }
            CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q))
                if *q > 0 && *q <= i128::MAX as u128 =>
            {
                let q = *q as i128;
                Some(Value::Int((*x + *y).rem_euclid(q)))
            }
            _ => x.checked_add(*y).map(Value::Int),
        },
        _ => None,
    }
}

fn compatible_algebraic_domains(a: &CanonType, b: &CanonType) -> bool {
    a == b
        || matches!(
            (a, b),
            (CanonType::Byte, CanonType::Bits(Some(8)))
                | (CanonType::Bits(Some(8)), CanonType::Byte)
        )
}

/// Detect pure standalone binary algebraic multiplication / bitwise-AND operators
/// (`gf_mul`, `*`, `&`) using ring/boolean axioms rather than `f(pt, 0) == 0` alone:
/// 1. Two-sided zero absorption: `f(x, 0) == f(y, 0) == f(0, k1) == f(0, k2) == 0`
/// 2. Commutativity: `f(x, k1) == f(k1, x)` and `f(y, k2) == f(k2, y)`
/// 3. Distributivity over XOR (for `GF(2^n)` mul / `&`) or addition (for `*`) on
///    two distinct non-trivial keys `k1, k2 >= 2`, combined with either multiplicative
///    identity `1` (`f(a, 1) == a && f(1, a) == a`) or idempotence (`f(a, a) == a`).
#[allow(clippy::too_many_arguments)]
pub(super) fn is_algebraic_mul_operator(
    session: &mut EvalSession,
    cand: &CandidateFn<'_>,
    msg_idx: usize,
    key_idx: usize,
    msg_canon: &CanonType,
    key_canon: &CanonType,
    total: u128,
    rng: &mut ProbeRng,
) -> bool {
    if cand.params.len() != 2 || !compatible_algebraic_domains(msg_canon, key_canon) {
        return false;
    }
    let Some(zero_m) = key_value_from_index(msg_canon, 0) else {
        return false;
    };
    let Some(zero_k) = key_value_from_index(key_canon, 0) else {
        return false;
    };
    let Some(one_m) = key_value_from_index(msg_canon, 1) else {
        return false;
    };
    let Some(one_k) = key_value_from_index(key_canon, 1) else {
        return false;
    };
    let eq = proofoven_eval::stdlib::values_equal;
    let eval2 = |session: &mut EvalSession, m: &Value, k: &Value| -> Option<Value> {
        let args = make_ordered_args(2, msg_idx, Some(key_idx), m.clone(), Some(k.clone()))?;
        call_fn_with_budget(session, &cand.dispatch_name, args, CA_EVAL_MAX_STEPS).ok()
    };

    if total == 2 {
        return eval2(session, &zero_m, &zero_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &zero_m, &one_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &one_m, &zero_k).is_some_and(|v| eq(&v, &zero_k))
            && eval2(session, &one_m, &one_k).is_some_and(|v| eq(&v, &one_k));
    }
    if total < 4 {
        return false;
    }

    let pick_ge2 = |rng: &mut ProbeRng, avoid: &[u128]| -> u128 {
        let span = total - 2;
        for _ in 0..16 {
            let v = 2 + ((rng.next() as u128) % span);
            if !avoid.contains(&v) {
                return v;
            }
        }
        (2..total).find(|v| !avoid.contains(v)).unwrap_or(2)
    };
    let x_idx = pick_ge2(rng, &[]);
    let y_idx = pick_ge2(rng, &[x_idx]);
    let k1_idx = pick_ge2(rng, &[x_idx, y_idx]);
    let k2_idx = pick_ge2(rng, &[x_idx, y_idx, k1_idx]);
    let (Some(x), Some(y), Some(k1), Some(k2)) = (
        key_value_from_index(msg_canon, x_idx),
        key_value_from_index(msg_canon, y_idx),
        key_value_from_index(key_canon, k1_idx),
        key_value_from_index(key_canon, k2_idx),
    ) else {
        return false;
    };
    let (Some(x_as_k), Some(y_as_k), Some(k1_as_m), Some(k2_as_m)) = (
        key_value_from_index(key_canon, x_idx),
        key_value_from_index(key_canon, y_idx),
        key_value_from_index(msg_canon, k1_idx),
        key_value_from_index(msg_canon, k2_idx),
    ) else {
        return false;
    };

    // 1. Two-sided zero absorption.
    if !eval2(session, &x, &zero_k).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &y, &zero_k).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &zero_m, &k1).is_some_and(|v| eq(&v, &zero_k))
        || !eval2(session, &zero_m, &k2).is_some_and(|v| eq(&v, &zero_k))
    {
        return false;
    }

    // 2. Commutativity on two distinct pairs.
    let (Some(xk1), Some(k1x), Some(yk2), Some(k2y)) = (
        eval2(session, &x, &k1),
        eval2(session, &k1_as_m, &x_as_k),
        eval2(session, &y, &k2),
        eval2(session, &k2_as_m, &y_as_k),
    ) else {
        return false;
    };
    if !eq(&xk1, &k1x) || !eq(&yk2, &k2y) {
        return false;
    }
    let Some(yk1) = eval2(session, &y, &k1) else {
        return false;
    };
    let Some(xk2) = eval2(session, &x, &k2) else {
        return false;
    };

    // 3. Distributivity over XOR (GF(2^n) mul, bitwise `&`) or over addition (integer/mod `*`).
    let xor_dist = value_xor_elem(&x, &y).is_some_and(|xy| {
        let ok_k1 = eval2(session, &xy, &k1)
            .zip(value_xor_elem(&xk1, &yk1))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        let ok_k2 = eval2(session, &xy, &k2)
            .zip(value_xor_elem(&xk2, &yk2))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        ok_k1 && ok_k2
    });
    let add_dist = value_add_in_canon(&x, &y, msg_canon).is_some_and(|xy| {
        let ok_k1 = eval2(session, &xy, &k1)
            .zip(value_add_in_canon(&xk1, &yk1, msg_canon))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        let ok_k2 = eval2(session, &xy, &k2)
            .zip(value_add_in_canon(&xk2, &yk2, msg_canon))
            .is_some_and(|(lhs, rhs)| eq(&lhs, &rhs));
        ok_k1 && ok_k2
    });
    if !xor_dist && !add_dist {
        return false;
    }

    // 4. Multiplicative identity `1` (for `gf_mul` / `*`) or idempotence (for `&`).
    let has_identity = eval2(session, &x, &one_k).is_some_and(|v| eq(&v, &x))
        && eval2(session, &y, &one_k).is_some_and(|v| eq(&v, &y))
        && eval2(session, &one_m, &k1).is_some_and(|v| eq(&v, &k1))
        && eval2(session, &one_m, &k2).is_some_and(|v| eq(&v, &k2));
    if has_identity {
        return true;
    }
    xor_dist
        && eval2(session, &x, &x_as_k).is_some_and(|v| eq(&v, &x))
        && eval2(session, &y, &y_as_k).is_some_and(|v| eq(&v, &y))
        && eval2(session, &k1_as_m, &k1).is_some_and(|v| eq(&v, &k1))
}

