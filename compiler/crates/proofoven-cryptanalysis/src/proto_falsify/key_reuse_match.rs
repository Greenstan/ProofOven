use crate::witness::AttackWitness;
use num_traits::ToPrimitive;
use proofoven_eval::{EvalSession, Value};
use proofoven_ir::TypedIr;
use proofoven_ir::type_canon::CanonType;
use std::collections::BTreeMap;

use super::driver::CandidateFn;
use super::eval_session::{CA_EVAL_MAX_STEPS, ProbeRng, build_eval_session, call_fn_with_budget};
use super::key_reuse_game::{probe_key_reuse_function, probe_key_reuse_game};
use super::keyspace::sample_probe_value;
use super::scheme_games::{KEY_REUSE_TRIALS, KeyReuseRelation};

pub(super) fn probe_key_reuse_eval(
    ir: &TypedIr,
    candidates: &[CandidateFn<'_>],
    attack_opts: crate::AttackOptions,
    witnesses: &mut Vec<AttackWitness>,
) {
    let findings = proofoven_ir::freshness::scan_key_reuse(ir);
    let mut groups: BTreeMap<(String, bool), Vec<proofoven_ir::freshness::KeyReuseFinding>> =
        BTreeMap::new();
    for f in findings {
        if f.policy != proofoven_ir::freshness::ReusePolicy::OneTimeMask {
            continue;
        }
        groups
            .entry((f.target.clone(), f.in_function))
            .or_default()
            .push(f);
    }
    if groups.is_empty() {
        return;
    }

    // Domain-separate the key-reuse probe RNG from the cipher probes; seed still
    // comes exclusively from AttackOptions / CLI `--seed`.
    let mut rng = ProbeRng::new(attack_opts.seed ^ 0x4B52_3235_0000_0001);
    let mut fn_session = if groups.keys().any(|(_, is_fn)| *is_fn) {
        Some(build_eval_session(&ir.ast, attack_opts.seed))
    } else {
        None
    };

    for ((target, in_function), group) in groups {
        let witness = if in_function {
            match fn_session.as_mut() {
                Some(session) => {
                    probe_key_reuse_function(session, candidates, &target, &group, &mut rng)
                }
                None => None,
            }
        } else {
            probe_key_reuse_game(ir, &target, &group, attack_opts.seed, &mut rng)
        };
        if let Some(w) = witness {
            witnesses.push(w);
        }
    }
}

pub(super) fn fresh_random_bytes(rng: &mut ProbeRng, len: usize) -> Value {
    Value::Bytes(rng.bytes(len))
}

pub(super) fn fresh_message_len(rng: &mut ProbeRng) -> usize {
    16 + rng.range_usize(17)
}

pub(super) fn canon_is_bytes_like(canon: &CanonType) -> bool {
    matches!(
        canon,
        CanonType::Any
            | CanonType::Bytes
            | CanonType::Bits(_)
            | CanonType::Array(_, _)
    )
}

pub(super) fn fresh_arg_for_canon(
    canon: &CanonType,
    rng: &mut ProbeRng,
    len_hint: Option<usize>,
) -> Option<Value> {
    match canon {
        CanonType::Any | CanonType::Bytes | CanonType::Bits(None) => {
            let len = match len_hint {
                Some(n) => n,
                None => fresh_message_len(rng),
            };
            Some(fresh_random_bytes(rng, len))
        }
        other => sample_probe_value(other, rng.next(), len_hint),
    }
}

pub(super) fn fresh_message_pair_for_canons(
    c1: &CanonType,
    c2: &CanonType,
    rng: &mut ProbeRng,
    len_hint: Option<usize>,
) -> Option<(Value, Value)> {
    if canon_is_bytes_like(c1) && canon_is_bytes_like(c2) {
        for _ in 0..8 {
            let len = len_hint.unwrap_or_else(|| fresh_message_len(rng));
            let m1 = fresh_random_bytes(rng, len);
            let m2 = fresh_random_bytes(rng, len);
            if m1 != m2 {
                return Some((m1, m2));
            }
        }
        return None;
    }
    for _ in 0..16 {
        let m1 = fresh_arg_for_canon(c1, rng, None)?;
        let m2 = fresh_arg_for_canon(c2, rng, None)?;
        if m1 != m2 {
            return Some((m1, m2));
        }
    }
    None
}

const MAX_OUTPUT_PAIR_SCAN: usize = 256;
const MAX_OUTPUT_PAIR_FALLBACK_SCAN: usize = 64;
const MAX_OUTPUT_PAIR_MATCHES: usize = 1024;

/// Find distinct index pairs `(a, b)` with `a < b` in tuple/list outputs of length >= 2
/// satisfying `relation(m1, m2, out[a], out[b])`.
///
/// Uses `BTreeMap` target bucketing (`O(n log n)`) up to `MAX_OUTPUT_PAIR_SCAN` elements for
/// `Bytes` and scalar integer outputs, avoiding silent truncation at 16 elements and avoiding
/// quadratic scans on large tuples/lists; falls back to pairwise scan up to
/// `MAX_OUTPUT_PAIR_FALLBACK_SCAN` for nested lists or heterogeneous values.
fn as_raw_bytes(v: &Value) -> Option<&[u8]> {
    match v {
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } => Some(bs.as_slice()),
        _ => None,
    }
}

fn find_matching_output_pairs(
    out: &Value,
    relation: KeyReuseRelation,
    m1: &Value,
    m2: &Value,
) -> Option<Vec<(usize, usize)>> {
    let xs = match out {
        Value::Tuple(xs) | Value::List(xs) if xs.len() >= 2 => xs,
        _ => return None,
    };
    let cap = xs.len().min(MAX_OUTPUT_PAIR_SCAN);
    let mut matches = Vec::new();

    match (relation, as_raw_bytes(m1), as_raw_bytes(m2)) {
        (KeyReuseRelation::Xor, Some(a), Some(b))
            if !a.is_empty() && a.len() == b.len() && a != b =>
        {
            let diff: Vec<u8> = a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect();
            let mut seen: BTreeMap<&[u8], Vec<usize>> = BTreeMap::new();
            let mut target = vec![0u8; diff.len()];
            for (idx, val) in xs.iter().take(cap).enumerate() {
                if let Some(bs) = as_raw_bytes(val)
                    && bs.len() == diff.len()
                {
                    for i in 0..diff.len() {
                        target[i] = bs[i] ^ diff[i];
                    }
                    if let Some(prev_idxs) = seen.get(target.as_slice()) {
                        for &p_idx in prev_idxs {
                            if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                matches.push((p_idx, idx));
                                if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                    return Some(matches);
                                }
                            }
                        }
                    }
                    seen.entry(bs).or_default().push(idx);
                }
            }
            return Some(matches);
        }
        (KeyReuseRelation::Additive(modulus), Some(a), Some(b))
            if !a.is_empty() && a.len() == b.len() && a != b =>
        {
            if let Some(n) = modulus.map(i128::from).filter(|&q| q > 0 && q <= 256) {
                let norm = |x: u8| (x as i128).rem_euclid(n);
                let diff: Vec<i128> = a
                    .iter()
                    .zip(b.iter())
                    .map(|(&x, &y)| (norm(x) - norm(y)).rem_euclid(n))
                    .collect();
                let mut seen: BTreeMap<Vec<u8>, Vec<usize>> = BTreeMap::new();
                for (idx, val) in xs.iter().take(cap).enumerate() {
                    if let Some(bs) = as_raw_bytes(val)
                        && bs.len() == diff.len()
                    {
                        let key: Vec<u8> = bs.iter().map(|&x| norm(x) as u8).collect();
                        let target: Vec<u8> = key
                            .iter()
                            .zip(diff.iter())
                            .map(|(&x, &d)| (x as i128 + d).rem_euclid(n) as u8)
                            .collect();
                        if let Some(prev_idxs) = seen.get(&target) {
                            for &p_idx in prev_idxs {
                                if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                    matches.push((p_idx, idx));
                                    if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                        return Some(matches);
                                    }
                                }
                            }
                        }
                        seen.entry(key).or_default().push(idx);
                    }
                }
                return Some(matches);
            }
        }
        (KeyReuseRelation::Xor, _, _) => {
            if let (Some(a), Some(b)) = (value_as_i128(m1), value_as_i128(m2))
                && a != b
            {
                let diff = a ^ b;
                let mut seen: BTreeMap<i128, Vec<usize>> = BTreeMap::new();
                for (idx, val) in xs.iter().take(cap).enumerate() {
                    if let Some(cv) = value_as_i128(val) {
                        let target = cv ^ diff;
                        if let Some(prev_idxs) = seen.get(&target) {
                            for &p_idx in prev_idxs {
                                if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                    matches.push((p_idx, idx));
                                    if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                        return Some(matches);
                                    }
                                }
                            }
                        }
                        seen.entry(cv).or_default().push(idx);
                    }
                }
                return Some(matches);
            }
        }
        (KeyReuseRelation::Additive(modulus), _, _) => {
            if let (Some(a), Some(b)) = (value_as_i128(m1), value_as_i128(m2))
                && a != b
            {
                let common_mod = modulus.map(i128::from).or_else(|| {
                    value_modulus(m1).filter(|&q| value_modulus(m2) == Some(q))
                });
                let has_mixed_mod = common_mod.is_none()
                    && xs.iter().take(cap).any(|v| value_modulus(v).is_some());
                if let Some(n) = common_mod.filter(|&q| q > 0)
                    && !has_mixed_mod
                {
                    let diff = (a - b).rem_euclid(n);
                    let mut seen: BTreeMap<i128, Vec<usize>> = BTreeMap::new();
                    for (idx, val) in xs.iter().take(cap).enumerate() {
                        if let Some(cv) = value_as_i128(val) {
                            let key = cv.rem_euclid(n);
                            let target = (key + diff).rem_euclid(n);
                            if let Some(prev_idxs) = seen.get(&target) {
                                for &p_idx in prev_idxs {
                                    if relation_holds(relation, m1, m2, &xs[p_idx], val) {
                                        matches.push((p_idx, idx));
                                        if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                                            return Some(matches);
                                        }
                                    }
                                }
                            }
                            seen.entry(key).or_default().push(idx);
                        }
                    }
                    return Some(matches);
                }
            }
        }
    }

    let fb_cap = xs.len().min(MAX_OUTPUT_PAIR_FALLBACK_SCAN);
    for a in 0..fb_cap {
        for b in (a + 1)..fb_cap {
            if relation_holds(relation, m1, m2, &xs[a], &xs[b]) {
                matches.push((a, b));
                if matches.len() >= MAX_OUTPUT_PAIR_MATCHES {
                    return Some(matches);
                }
            }
        }
    }
    Some(matches)
}

fn value_as_i128(v: &Value) -> Option<i128> {
    match v {
        Value::Int(n) => Some(*n),
        Value::Byte(b) => Some(*b as i128),
        Value::BigInt(n) => n.to_i128(),
        Value::ModInt { val, .. } => val.to_i128(),
        _ => None,
    }
}

fn value_modulus(v: &Value) -> Option<i128> {
    match v {
        Value::ModInt { modulus, .. } => modulus.to_i128().filter(|m| *m > 0),
        _ => None,
    }
}

fn check_xor_relation_values(m1: &Value, m2: &Value, c1: &Value, c2: &Value) -> bool {
    if m1 == m2 || (c1 == m1 && c2 == m2) {
        return false;
    }
    if let (Some(a), Some(b), Some(c), Some(d)) = (
        as_raw_bytes(m1),
        as_raw_bytes(m2),
        as_raw_bytes(c1),
        as_raw_bytes(c2),
    ) {
        return !a.is_empty()
            && a.len() == b.len()
            && a.len() == c.len()
            && a.len() == d.len()
            && (0..a.len()).all(|i| (a[i] ^ b[i]) == (c[i] ^ d[i]));
    }
    match (m1, m2, c1, c2) {
        (Value::List(a), Value::List(b), Value::List(c), Value::List(d)) => {
            !a.is_empty()
                && a.len() == b.len()
                && a.len() == c.len()
                && a.len() == d.len()
                && (0..a.len()).all(|i| {
                    check_xor_relation_values(&a[i], &b[i], &c[i], &d[i])
                })
        }
        _ => match (
            value_as_i128(m1),
            value_as_i128(m2),
            value_as_i128(c1),
            value_as_i128(c2),
        ) {
            (Some(a), Some(b), Some(c), Some(d)) => {
                (a ^ b) == (c ^ d) && !(c == a && d == b)
            }
            _ => false,
        },
    }
}

fn check_additive_relation_values(
    m1: &Value,
    m2: &Value,
    c1: &Value,
    c2: &Value,
    modulus: Option<u64>,
) -> bool {
    if m1 == m2 || (c1 == m1 && c2 == m2) {
        return false;
    }
    if let (Some(a), Some(b), Some(c), Some(d)) = (
        as_raw_bytes(m1),
        as_raw_bytes(m2),
        as_raw_bytes(c1),
        as_raw_bytes(c2),
    ) {
        let Some(n) = modulus.map(i128::from).or_else(|| value_modulus(c1)) else {
            return false;
        };
        if n <= 0
            || a.is_empty()
            || a.len() != b.len()
            || a.len() != c.len()
            || a.len() != d.len()
        {
            return false;
        }
        let norm = |x: u8| (x as i128).rem_euclid(n);
        return a.iter().zip(b.iter()).zip(c.iter().zip(d.iter())).all(
            |((&a_i, &b_i), (&c_i, &d_i))| {
                (norm(c_i) - norm(d_i)).rem_euclid(n)
                    == (norm(a_i) - norm(b_i)).rem_euclid(n)
            },
        );
    }
    match (m1, m2, c1, c2) {
        (Value::List(a), Value::List(b), Value::List(c), Value::List(d)) => {
            !a.is_empty()
                && a.len() == b.len()
                && a.len() == c.len()
                && a.len() == d.len()
                && (0..a.len()).all(|i| {
                    check_additive_relation_values(&a[i], &b[i], &c[i], &d[i], modulus)
                })
        }
        _ => {
            let n = modulus
                .map(i128::from)
                .or_else(|| {
                    value_modulus(m1)
                        .filter(|&q| value_modulus(m2) == Some(q))
                        .filter(|&q| value_modulus(c1) == Some(q))
                        .filter(|&q| value_modulus(c2) == Some(q))
                })
                .or_else(|| value_modulus(c1));
            let Some(n) = n.filter(|q| *q > 0) else {
                return false;
            };
            match (
                value_as_i128(m1),
                value_as_i128(m2),
                value_as_i128(c1),
                value_as_i128(c2),
            ) {
                (Some(a), Some(b), Some(c), Some(d)) => {
                    let diff_m = (a - b).rem_euclid(n);
                    let diff_c = (c - d).rem_euclid(n);
                    diff_m != 0 && diff_m == diff_c && !(c == a && d == b)
                }
                _ => false,
            }
        }
    }
}

fn relation_holds(
    relation: KeyReuseRelation,
    m1: &Value,
    m2: &Value,
    c1: &Value,
    c2: &Value,
) -> bool {
    match relation {
        KeyReuseRelation::Xor => check_xor_relation_values(m1, m2, c1, c2),
        KeyReuseRelation::Additive(n) => check_additive_relation_values(m1, m2, c1, c2, n),
    }
}

pub(super) fn value_message_bytes(v: &Value) -> u64 {
    match v {
        Value::Bytes(b) | Value::Bits { bytes: b, .. } => b.len() as u64,
        Value::List(xs) => xs.iter().map(value_message_bytes).sum(),
        Value::Int(_) | Value::Byte(_) => 8,
        Value::BigInt(_) | Value::ModInt { .. } => 16,
        _ => 0,
    }
}

pub(super) fn verify_key_reuse_trials<F>(
    session: &mut EvalSession,
    dispatch: &str,
    relation: KeyReuseRelation,
    mut build_args: F,
    rng: &mut ProbeRng,
) -> Option<(usize, u64)>
where
    F: FnMut(&mut ProbeRng) -> Option<(Vec<Value>, Value, Value)>,
{
    let mut data_bytes = 0u64;
    let mut surviving: Option<Vec<(usize, usize)>> = None;
    let mut hits = 0usize;
    for _ in 0..KEY_REUSE_TRIALS {
        let (args, m1, m2) = build_args(rng)?;
        let out = call_fn_with_budget(session, dispatch, args, CA_EVAL_MAX_STEPS).ok()?;
        let next_surviving: Vec<(usize, usize)> = match surviving {
            None => find_matching_output_pairs(&out, relation, &m1, &m2)?,
            Some(prev) => {
                let xs = match &out {
                    Value::Tuple(xs) | Value::List(xs) if xs.len() >= 2 => xs,
                    _ => return None,
                };
                prev.into_iter()
                    .filter(|&(a, b)| {
                        a < xs.len()
                            && b < xs.len()
                            && relation_holds(relation, &m1, &m2, &xs[a], &xs[b])
                    })
                    .collect()
            }
        };
        if next_surviving.is_empty() {
            return None;
        }
        surviving = Some(next_surviving);
        hits += 1;
        data_bytes += value_message_bytes(&m1) + value_message_bytes(&m2);
    }
    Some((hits, data_bytes))
}

