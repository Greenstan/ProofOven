//! Exact finite simulator-view evaluator and total-variation distance helpers.

use super::reduction::{sim_expr_has_any_sample_var, sim_expr_has_honest_input};
use super::types::{SimExpr, MAX_SIM_FIN_EVAL_MODULUS};
use std::collections::{BTreeMap, BTreeSet};

/// Structured evaluation value mirroring `CoreV3Sim.SimVal`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SimValRust {
    Nat(u64),
    Pair(Box<SimValRust>, Box<SimValRust>),
    Err,
}

/// Evaluate `expr` over `ℤ_q` with fixed `secret`, `leak`, and uniform sample value `sample`.
pub fn eval_sim_expr_rust(
    q: u64,
    secret: u64,
    leak: u64,
    sample: u64,
    expr: &SimExpr,
) -> SimValRust {
    if q == 0 {
        return SimValRust::Err;
    }
    let q128 = q as u128;
    match expr {
        SimExpr::HonestInput { .. } => SimValRust::Nat(secret % q),
        SimExpr::Leakage { .. } => SimValRust::Nat(leak % q),
        SimExpr::SampleVar { .. } => SimValRust::Nat(sample % q),
        SimExpr::ConstNat { v } => SimValRust::Nat(*v % q),
        SimExpr::ModAdd { a, b } => match (
            eval_sim_expr_rust(q, secret, leak, sample, a),
            eval_sim_expr_rust(q, secret, leak, sample, b),
        ) {
            (SimValRust::Nat(x), SimValRust::Nat(y)) => {
                SimValRust::Nat(((x as u128 + y as u128) % q128) as u64)
            }
            _ => SimValRust::Err,
        },
        SimExpr::ModMul { a, b } => match (
            eval_sim_expr_rust(q, secret, leak, sample, a),
            eval_sim_expr_rust(q, secret, leak, sample, b),
        ) {
            (SimValRust::Nat(x), SimValRust::Nat(y)) => {
                SimValRust::Nat(((x as u128 * y as u128) % q128) as u64)
            }
            _ => SimValRust::Err,
        },
        SimExpr::Pair { a, b } => SimValRust::Pair(
            Box::new(eval_sim_expr_rust(q, secret, leak, sample, a)),
            Box::new(eval_sim_expr_rust(q, secret, leak, sample, b)),
        ),
        SimExpr::WrongSimOp { .. } => SimValRust::Err,
    }
}

fn eval_sim_scalar_for_hist(
    q: u64,
    secret: u64,
    leak: u64,
    sample: u64,
    expr: &SimExpr,
) -> Option<u64> {
    match expr {
        SimExpr::Pair { a, b } => {
            if !sim_expr_has_any_sample_var(a) && !sim_expr_has_honest_input(a) {
                eval_sim_scalar_for_hist(q, secret, leak, sample, b)
            } else if !sim_expr_has_any_sample_var(b) && !sim_expr_has_honest_input(b) {
                eval_sim_scalar_for_hist(q, secret, leak, sample, a)
            } else {
                eval_sim_scalar_for_hist(q, secret, leak, sample, b)
            }
        }
        other => match eval_sim_expr_rust(q, secret, leak, sample, other) {
            SimValRust::Nat(v) => Some(v),
            SimValRust::Pair(_, _) | SimValRust::Err => None,
        },
    }
}

/// Exact finite simulator-view histogram over `0..q` (enumerating all `r in 0..q`).
/// Returns a `Vec<u64>` of length `q` where entry `v` counts outcomes hitting `v`,
/// or an empty `Vec` if `q == 0` or `q > MAX_SIM_FIN_EVAL_MODULUS`.
pub fn eval_sim_view_dist_rust(q: u64, secret: u64, leak: u64, expr: &SimExpr) -> Vec<u64> {
    if q == 0 || q > MAX_SIM_FIN_EVAL_MODULUS {
        return Vec::new();
    }
    let mut hist = vec![0u64; q as usize];
    for r in 0..q {
        if let Some(v) = eval_sim_scalar_for_hist(q, secret, leak, r, expr) {
            if (v as usize) < hist.len() {
                hist[v as usize] += 1;
            }
        }
    }
    hist
}

/// Exact structured finite distribution over `SimValRust` (preserving `Pair` values).
pub fn eval_sim_val_dist_rust(
    q: u64,
    secret: u64,
    leak: u64,
    expr: &SimExpr,
) -> BTreeMap<SimValRust, u64> {
    let mut dist = BTreeMap::new();
    if q == 0 || q > MAX_SIM_FIN_EVAL_MODULUS {
        return dist;
    }
    for r in 0..q {
        let v = eval_sim_expr_rust(q, secret, leak, r, expr);
        *dist.entry(v).or_insert(0) += 1;
    }
    dist
}

/// Exact total-variation distance `0.5 * sum_v |p_a(v) - p_b(v)|` between two
/// finite count histograms over `0..q`.
pub fn total_variation_distance(hist_a: &[u64], hist_b: &[u64]) -> f64 {
    let total_a: u128 = hist_a.iter().map(|&c| c as u128).sum();
    let total_b: u128 = hist_b.iter().map(|&c| c as u128).sum();
    if total_a == 0 || total_b == 0 {
        return if total_a == total_b { 0.0 } else { 1.0 };
    }
    let len = hist_a.len().max(hist_b.len());
    let mut l1 = 0.0f64;
    for i in 0..len {
        let pa = (*hist_a.get(i).unwrap_or(&0) as f64) / (total_a as f64);
        let pb = (*hist_b.get(i).unwrap_or(&0) as f64) / (total_b as f64);
        l1 += (pa - pb).abs();
    }
    0.5 * l1
}

/// Exact total-variation distance between two structured `SimValRust` distributions.
pub fn total_variation_distance_vals(
    a: &BTreeMap<SimValRust, u64>,
    b: &BTreeMap<SimValRust, u64>,
) -> f64 {
    let total_a: u128 = a.values().map(|&c| c as u128).sum();
    let total_b: u128 = b.values().map(|&c| c as u128).sum();
    if total_a == 0 || total_b == 0 {
        return if total_a == total_b { 0.0 } else { 1.0 };
    }
    let mut keys: BTreeSet<&SimValRust> = BTreeSet::new();
    keys.extend(a.keys());
    keys.extend(b.keys());
    let mut l1 = 0.0f64;
    for k in keys {
        let pa = (*a.get(k).unwrap_or(&0) as f64) / (total_a as f64);
        let pb = (*b.get(k).unwrap_or(&0) as f64) / (total_b as f64);
        l1 += (pa - pb).abs();
    }
    0.5 * l1
}
