//! Resource limits, simulator isolation predicate, corruption-case coverage, and step checks.

use super::types::{
    CorruptionCaseCert, SimExpr, SimStepV3, MAX_SIM_CASES, MAX_SIM_EXPR_DEPTH, MAX_SIM_EXPR_NODES,
    MAX_SIM_PARTIES,
};
use std::collections::BTreeSet;

// ============================================================================
// 1. Static Resource Limits, Isolation Predicate & Sample-Var Analysis
// ============================================================================

pub(super) fn validate_sim_expr_limits(expr: &SimExpr) -> Result<usize, String> {
    let mut stack: Vec<(&SimExpr, usize)> = vec![(expr, 1)];
    let mut nodes: usize = 0;
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_SIM_EXPR_DEPTH {
            return Err(format!(
                "SimExpr depth {} exceeds limit {}",
                depth, MAX_SIM_EXPR_DEPTH
            ));
        }
        nodes = nodes.saturating_add(1);
        if nodes > MAX_SIM_EXPR_NODES {
            return Err(format!(
                "SimExpr node count {} exceeds limit {}",
                nodes, MAX_SIM_EXPR_NODES
            ));
        }
        match e {
            SimExpr::HonestInput { .. }
            | SimExpr::Leakage { .. }
            | SimExpr::SampleVar { .. }
            | SimExpr::ConstNat { .. }
            | SimExpr::WrongSimOp { .. } => {}
            SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
        }
    }
    Ok(nodes)
}

pub(super) fn validate_sim_step_limits(step: &SimStepV3) -> Result<(), String> {
    let mut cur = step;
    let mut depth = 1usize;
    loop {
        if depth > MAX_SIM_EXPR_DEPTH {
            return Err(format!(
                "SimStepV3 depth {} exceeds limit {}",
                depth, MAX_SIM_EXPR_DEPTH
            ));
        }
        match cur {
            SimStepV3::OtpUniformMask { .. } | SimStepV3::ShamirLinearMask { .. } => return Ok(()),
            SimStepV3::PairLeft { step: inner } | SimStepV3::PairRight { step: inner } => {
                cur = inner;
                depth += 1;
            }
        }
    }
}

/// Strict simulator isolation predicate mirroring `CoreV3Sim.simIsIsolated`:
/// - Rejects ANY `HonestInput`,
/// - Rejects ANY `Leakage` name not in `allowed_leakage`,
/// - Rejects ANY `WrongSimOp`.
pub fn sim_is_isolated(allowed_leakage: &[String], expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. } => false,
        SimExpr::Leakage { name } => allowed_leakage.iter().any(|allowed| allowed == name),
        SimExpr::SampleVar { .. } | SimExpr::ConstNat { .. } => true,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_is_isolated(allowed_leakage, a) && sim_is_isolated(allowed_leakage, b)
        }
        SimExpr::WrongSimOp { .. } => false,
    }
}

/// Returns `true` iff `expr` references `SampleVar { name }` where `name == var`.
/// Mirrors `CoreV3Sim.simExprHasSampleVar`.
pub fn sim_expr_has_sample_var(var: &str, expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. }
        | SimExpr::Leakage { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::SampleVar { name } => name == var,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_sample_var(var, a) || sim_expr_has_sample_var(var, b)
        }
    }
}

pub(super) fn sim_expr_has_any_sample_var(expr: &SimExpr) -> bool {
    match expr {
        SimExpr::SampleVar { .. } => true,
        SimExpr::HonestInput { .. }
        | SimExpr::Leakage { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_any_sample_var(a) || sim_expr_has_any_sample_var(b)
        }
    }
}

pub(super) fn sim_expr_has_honest_input(expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. } => true,
        SimExpr::Leakage { .. }
        | SimExpr::SampleVar { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_honest_input(a) || sim_expr_has_honest_input(b)
        }
    }
}

// ============================================================================
// 2. Corruption-Case Coverage & Simulation Step Verifier
// ============================================================================

fn binom_capped(n: u64, k: u64, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 1..=k {
        acc = acc.saturating_mul((n - k + i) as u128) / (i as u128);
        if acc > cap as u128 {
            return None;
        }
    }
    Some(acc as usize)
}

fn combinations_rec(
    pool: &[u64],
    k: usize,
    cur: &mut Vec<u64>,
    out: &mut Vec<Vec<u64>>,
) {
    if k == 0 {
        out.push(cur.clone());
        return;
    }
    if pool.len() < k {
        return;
    }
    for idx in 0..=(pool.len() - k) {
        cur.push(pool[idx]);
        combinations_rec(&pool[idx + 1..], k - 1, cur, out);
        cur.pop();
    }
}

/// Enumerate all required maximal passive corruption sets of size `threshold`
/// among parties `1..=total_parties`, mirroring `CoreV3Sim.requiredCorruptionSets`.
pub fn required_corruption_sets(
    total_parties: u64,
    threshold: u64,
) -> Result<Vec<Vec<u64>>, String> {
    if total_parties == 0 {
        return Err("total_parties must be >= 1".to_string());
    }
    if total_parties > MAX_SIM_PARTIES {
        return Err(format!(
            "total_parties {} exceeds limit {}",
            total_parties, MAX_SIM_PARTIES
        ));
    }
    if threshold >= total_parties {
        return Err(format!(
            "threshold {} must be strictly less than total_parties {}",
            threshold, total_parties
        ));
    }
    let expected = binom_capped(total_parties, threshold, MAX_SIM_CASES).ok_or_else(|| {
        format!(
            "required corruption sets C({}, {}) exceeds limit {}",
            total_parties, threshold, MAX_SIM_CASES
        )
    })?;
    let pool: Vec<u64> = (1..=total_parties).collect();
    let mut out = Vec::with_capacity(expected);
    let mut cur = Vec::with_capacity(threshold as usize);
    combinations_rec(&pool, threshold as usize, &mut cur, &mut out);
    Ok(out)
}

fn is_strictly_sorted_in_range(total_parties: u64, parties: &[u64]) -> bool {
    let mut prev = 0u64;
    for &p in parties {
        if p <= prev || p > total_parties {
            return false;
        }
        prev = p;
    }
    true
}

/// Verify passive corruption-case coverage mirroring `CoreV3Sim.checkCorruptionCoverage`.
/// Rejects missing cases (`mf05`), duplicates, out-of-range indices, unsorted subsets,
/// and subsets larger than `threshold`.
pub fn check_corruption_coverage(
    total_parties: u64,
    threshold: u64,
    cases: &[CorruptionCaseCert],
) -> Result<(), String> {
    if cases.len() > MAX_SIM_CASES {
        return Err(format!(
            "cases count {} exceeds limit {}",
            cases.len(),
            MAX_SIM_CASES
        ));
    }
    let required = required_corruption_sets(total_parties, threshold)?;
    let mut seen: BTreeSet<Vec<u64>> = BTreeSet::new();

    for c in cases {
        if !is_strictly_sorted_in_range(total_parties, &c.corrupted_parties) {
            return Err(format!(
                "case `{}` has unsorted or out-of-range corrupted_parties {:?} for total_parties={}",
                c.case_name, c.corrupted_parties, total_parties
            ));
        }
        if (c.corrupted_parties.len() as u64) > threshold {
            return Err(format!(
                "case `{}` corrupts {} parties, exceeding threshold {}",
                c.case_name,
                c.corrupted_parties.len(),
                threshold
            ));
        }
        if !seen.insert(c.corrupted_parties.clone()) {
            return Err(format!(
                "duplicate corruption case for corrupted_parties {:?}",
                c.corrupted_parties
            ));
        }
    }

    for req in &required {
        if !seen.contains(req) {
            return Err(format!(
                "missing required passive corruption case for parties {:?}",
                req
            ));
        }
    }

    Ok(())
}

/// Verify a single `SimStepV3` relating `real_view` (over `real_var`) to `sim_view`
/// (over `sim_var`) modulo `q`, mirroring `CoreV3Sim.checkSimStepV3` 1-to-1.
pub fn check_sim_step_v3(
    q: u64,
    real_var: &str,
    sim_var: &str,
    real_view: &SimExpr,
    sim_view: &SimExpr,
    step: &SimStepV3,
) -> Result<(), String> {
    if q == 0 {
        return Err("modulus q must be >= 1".to_string());
    }
    match step {
        SimStepV3::OtpUniformMask { honest_party } => {
            let expected_sim = SimExpr::SampleVar {
                name: sim_var.to_string(),
            };
            if sim_view != &expected_sim {
                return Err(format!(
                    "OtpUniformMask expects sim_view = SampleVar({:?}), found {:?}",
                    sim_var, sim_view
                ));
            }
            let h = SimExpr::HonestInput {
                party: honest_party.clone(),
            };
            let s = SimExpr::SampleVar {
                name: real_var.to_string(),
            };
            let ok = *real_view
                == SimExpr::ModAdd {
                    a: Box::new(h.clone()),
                    b: Box::new(s.clone()),
                }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(s),
                        b: Box::new(h),
                    };
            if !ok {
                return Err(format!(
                    "OtpUniformMask real_view {:?} is not a uniform additive mask of HonestInput({:?}) with SampleVar({:?})",
                    real_view, honest_party, real_var
                ));
            }
            Ok(())
        }
        SimStepV3::ShamirLinearMask {
            honest_party,
            party_idx,
            inv_idx,
        } => {
            if *party_idx == 0 || *party_idx >= q {
                return Err(format!(
                    "ShamirLinearMask party_idx {} must satisfy 0 < party_idx < {}",
                    party_idx, q
                ));
            }
            let prod_mod = ((*party_idx as u128) * (*inv_idx as u128)) % (q as u128);
            if prod_mod != 1 {
                return Err(format!(
                    "ShamirLinearMask invalid modular inverse: ({} * {}) % {} = {} != 1",
                    party_idx, inv_idx, q, prod_mod
                ));
            }
            let expected_sim = SimExpr::SampleVar {
                name: sim_var.to_string(),
            };
            if sim_view != &expected_sim {
                return Err(format!(
                    "ShamirLinearMask expects sim_view = SampleVar({:?}), found {:?}",
                    sim_var, sim_view
                ));
            }
            let h = SimExpr::HonestInput {
                party: honest_party.clone(),
            };
            let s = SimExpr::SampleVar {
                name: real_var.to_string(),
            };
            let c = SimExpr::ConstNat { v: *party_idx };
            let m1 = SimExpr::ModMul {
                a: Box::new(s.clone()),
                b: Box::new(c.clone()),
            };
            let m2 = SimExpr::ModMul {
                a: Box::new(c),
                b: Box::new(s),
            };
            let ok = *real_view
                == SimExpr::ModAdd {
                    a: Box::new(h.clone()),
                    b: Box::new(m1.clone()),
                }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(h.clone()),
                        b: Box::new(m2.clone()),
                    }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(m1),
                        b: Box::new(h.clone()),
                    }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(m2),
                        b: Box::new(h),
                    };
            if !ok {
                return Err(format!(
                    "ShamirLinearMask real_view {:?} is not a linear Shamir mask for party_idx={} with SampleVar({:?})",
                    real_view, party_idx, real_var
                ));
            }
            Ok(())
        }
        SimStepV3::PairLeft { step: inner } => match (real_view, sim_view) {
            (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) => {
                if rb != sb {
                    return Err("PairLeft right components must be identical".to_string());
                }
                if sim_expr_has_sample_var(real_var, rb) || sim_expr_has_sample_var(sim_var, sb) {
                    return Err(
                        "PairLeft right component must not depend on sampled variables".to_string(),
                    );
                }
                check_sim_step_v3(q, real_var, sim_var, ra, sa, inner)
            }
            _ => Err("PairLeft requires both real_view and sim_view to be Pair".to_string()),
        },
        SimStepV3::PairRight { step: inner } => match (real_view, sim_view) {
            (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) => {
                if ra != sa {
                    return Err("PairRight left components must be identical".to_string());
                }
                if sim_expr_has_sample_var(real_var, ra) || sim_expr_has_sample_var(sim_var, sa) {
                    return Err(
                        "PairRight left component must not depend on sampled variables".to_string(),
                    );
                }
                check_sim_step_v3(q, real_var, sim_var, rb, sb, inner)
            }
            _ => Err("PairRight requires both real_view and sim_view to be Pair".to_string()),
        },
    }
}
