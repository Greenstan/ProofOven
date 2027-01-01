use super::gso::ScaledGso;
use super::scalar::{round_scaled_f64_to_bigint, sub_scaled_row};
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};

/// Verify that `basis` satisfies both GSO size-reduction (`|mu[i][j]| <= 0.5 + 1e-6`)
/// and the Lovász condition (`||b*_k||^2 + 1e-9 >= (delta - mu[k][k-1]^2) * ||b*_{k-1}||^2`)
/// using overflow-safe exponent-scaled Gram-Schmidt orthogonalization.
pub fn verify_lovasz(basis: &[Vec<BigInt>], delta: f64) -> bool {
    let n = basis.len();
    if n <= 1 {
        return delta.is_finite() && delta > 0.25 && delta <= 1.0;
    }
    if !delta.is_finite() || delta <= 0.25 || delta > 1.0 {
        return false;
    }
    let gso = ScaledGso::compute(basis);

    // 1. Check size-reduction condition for all 0 <= j < i < n
    for i in 1..n {
        for j in 0..i {
            if gso.is_zero[j] {
                continue;
            }
            if gso.mu_abs_gt(i, j, 0.5 + 1e-6) {
                return false;
            }
            let mij = gso.mu_f64(i, j);
            if !mij.is_finite() || mij.abs() > 0.5 + 1e-6 {
                return false;
            }
        }
    }

    // 2. Check Lovász condition for all 1 <= k < n
    for k in 1..n {
        if gso.is_zero[k - 1] {
            continue;
        }
        let mu_k = gso.mu_f64(k, k - 1);
        if !mu_k.is_finite() {
            return false;
        }
        let rhs_factor = delta - mu_k * mu_k;
        if gso.is_zero[k] {
            if rhs_factor > 1e-9 {
                return false;
            }
            continue;
        }
        let ratio = gso.norm_sq_ratio(k, k - 1);
        if !ratio.is_finite() {
            // ratio == +inf means ||b*_k||^2 >> ||b*_{k-1}||^2, which trivially satisfies Lovász
            if ratio.is_nan() {
                return false;
            }
            continue;
        }
        if ratio + 1e-9 < rhs_factor {
            return false;
        }
    }

    true
}

#[inline]
pub(super) fn lll_tick_budget(
    max_ops: &mut Option<&mut u64>,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
    cost: u64,
) -> bool {
    if let Some(ops) = max_ops.as_deref_mut() {
        if *ops < cost {
            *ops = 0;
            return false;
        }
        *ops -= cost;
    }
    *tick = tick.wrapping_add(1);
    if deadline.is_some() && (*tick & 63) == 0 && deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return false;
    }
    true
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U, budget_hit)` where
/// `U` is an exact `m x m` unimodular matrix (`U * basis == B_red`, `|det(U)| == 1`),
/// and `budget_hit` is `true` if `max_swaps`, `max_ops`, or `deadline` was reached
/// before full convergence.
pub fn lll_reduce_with_transform_budget_deadline(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut ops_opt = Some(max_ops);
    lll_reduce_inner(basis, delta, max_swaps, &mut ops_opt, deadline)
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U, budget_hit)` where
/// `U` is an exact `m x m` unimodular matrix (`U * basis == B_red`, `|det(U)| == 1`),
/// and `budget_hit` is `true` if `max_swaps` was reached before full convergence.
pub fn lll_reduce_with_transform_budget(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut no_ops: Option<&mut u64> = None;
    lll_reduce_inner(basis, delta, max_swaps, &mut no_ops, None)
}

fn lll_reduce_inner(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
    max_ops: &mut Option<&mut u64>,
    deadline: Option<std::time::Instant>,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    let mut u: Vec<Vec<BigInt>> = (0..n)
        .map(|i| {
            let mut row = vec![BigInt::zero(); n];
            row[i] = BigInt::one();
            row
        })
        .collect();
    if !delta.is_finite() || delta <= 0.25 || delta > 1.0 {
        return (b, u, true);
    }
    if n <= 1 {
        return (b, u, false);
    }
    if max_ops.as_deref().is_some_and(|ops| *ops == 0)
        || deadline.is_some_and(|dl| std::time::Instant::now() >= dl)
    {
        return (b, u, true);
    }

    let d = b.first().map_or(0, Vec::len);
    let mut gso = ScaledGso::new(n, d);
    let mut valid_gso_upto: usize = 0;
    let mut swaps: usize = 0;
    let mut tick: u64 = 0;
    let mut k = 1usize;

    while k < n {
        if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
            return (b, u, true);
        }
        while valid_gso_upto <= k {
            let ok = if valid_gso_upto == k {
                gso.update_row_for_lll_limited(valid_gso_upto, &b, delta, max_ops, deadline, &mut tick)
            } else {
                gso.update_row_with_basis_limited(valid_gso_upto, &b, max_ops, deadline, &mut tick)
            };
            if !ok {
                return (b, u, true);
            }
            valid_gso_upto += 1;
        }

        // Exact GSO size-reduction of row k against j = k-1 ..= 0.
        // Dynamic pass bound scales with the actual exponent range so arbitrarily large
        // bit-width entries converge without hitting a fixed 64-pass cap.
        let max_mu_exp = (0..k)
            .filter(|&j| !gso.is_zero[j] && gso.mu_mant[k][j] != 0.0)
            .map(|j| gso.mu_exp[k][j].max(0) as usize)
            .max()
            .unwrap_or(0);
        let max_passes = (max_mu_exp / 24).saturating_add(64);
        for _pass in 0..max_passes {
            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                return (b, u, true);
            }
            let mut modified = false;
            let mut need_immediate_gso = false;

            // Fast online f64 mu shadow when all mu[k][0..k] are moderate
            let all_moderate = (0..k).all(|j| gso.mu_exp[k][j] <= 40);
            if all_moderate {
                let mut mu_k: Vec<f64> = (0..k).map(|j| gso.mu_f64(k, j)).collect();
                for j in (0..k).rev() {
                    if gso.is_zero[j] {
                        continue;
                    }
                    if mu_k[j].abs() > 0.5 {
                        let q = round_scaled_f64_to_bigint(mu_k[j], 0);
                        if !q.is_zero() {
                            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                                return (b, u, true);
                            }
                            let row_bj = b[j].clone();
                            let row_uj = u[j].clone();
                            sub_scaled_row(&mut b[k], &row_bj, &q);
                            sub_scaled_row(&mut u[k], &row_uj, &q);
                            modified = true;
                            if let Some(qf) = q.to_f64() {
                                mu_k[j] -= qf;
                                for l in 0..j {
                                    let mjl = gso.mu_f64(j, l);
                                    if mjl.is_finite() {
                                        mu_k[l] -= qf * mjl;
                                    } else {
                                        need_immediate_gso = true;
                                        break;
                                    }
                                }
                            } else {
                                need_immediate_gso = true;
                            }
                            if need_immediate_gso {
                                break;
                            }
                        }
                    }
                }
            } else {
                // High-exponent path: reduce highest-index violating j directly using exact
                // scaled rounding, then refresh GSO row k.
                for j in (0..k).rev() {
                    if gso.is_zero[j] {
                        continue;
                    }
                    if gso.mu_abs_gt(k, j, 0.5) {
                        let q = round_scaled_f64_to_bigint(gso.mu_mant[k][j], gso.mu_exp[k][j]);
                        if !q.is_zero() {
                            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                                return (b, u, true);
                            }
                            let row_bj = b[j].clone();
                            let row_uj = u[j].clone();
                            sub_scaled_row(&mut b[k], &row_bj, &q);
                            sub_scaled_row(&mut u[k], &row_uj, &q);
                            modified = true;
                            break;
                        }
                    }
                }
            }

            if !modified {
                break;
            }
            gso.invalidate_from(k);
            if !gso.update_row_for_lll_limited(k, &b, delta, max_ops, deadline, &mut tick) {
                return (b, u, true);
            }
            valid_gso_upto = k + 1;

            if !need_immediate_gso
                && (0..k).all(|j| gso.is_zero[j] || !gso.mu_abs_gt(k, j, 0.5 + 1e-9))
            {
                break;
            }
        }

        // Lovász condition check at k
        let lovasz_ok = if gso.is_zero[k - 1] {
            true
        } else if gso.is_zero[k] {
            // Dependent / zero row bubbles towards front (MLLL)
            false
        } else {
            let mu_k = gso.mu_f64(k, k - 1);
            let rhs = delta - mu_k * mu_k;
            let ratio = gso.norm_sq_ratio(k, k - 1);
            ratio.is_infinite() || (ratio + 1e-12 >= rhs)
        };

        if lovasz_ok {
            k += 1;
        } else {
            if swaps >= max_swaps {
                return (b, u, true);
            }
            b.swap(k, k - 1);
            u.swap(k, k - 1);
            swaps += 1;
            gso.invalidate_from(k - 1);
            valid_gso_upto = k - 1;
            if k > 1 {
                k -= 1;
            }
        }
    }

    (b, u, false)
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U)` with exact
/// unimodular transformation matrix `U` (`U * basis == B_red`, `|det(U)| == 1`).
pub fn lll_reduce_with_transform(
    basis: &[Vec<BigInt>],
    delta: f64,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let (b_red, u, _) = lll_reduce_with_transform_budget(basis, delta, 200_000);
    (b_red, u)
}

/// Clean-room LLL lattice basis reduction (default Lovász parameter `delta = 0.99`).
/// Uses exponent-scaled Gram-Schmidt with exact `BigInt` basis updates and a
/// hard swap budget (`max_swaps = 200_000`) to guarantee termination.
pub fn lll_reduce(basis: &[Vec<BigInt>], delta: f64) -> Vec<Vec<BigInt>> {
    lll_reduce_with_transform_budget(basis, delta, 200_000).0
}
