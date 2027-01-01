use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

// ---------------------------------------------------------------------------
// Higher-precision fixed-point LLL for lattices with large dynamic range
// ---------------------------------------------------------------------------

fn hp_fdot(a: &[BigInt], b: &[BigInt], prec: u32) -> BigInt {
    let mut sum = BigInt::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            sum += x * y;
        }
    }
    sum >> prec
}

fn hp_fdiv(a: &BigInt, b: &BigInt, prec: u32) -> BigInt {
    if b.is_zero() {
        return BigInt::zero();
    }
    let num = a << prec;
    if b.is_negative() {
        -(num / (-b))
    } else {
        num / b
    }
}

fn hp_fmul(a: &BigInt, b: &BigInt, prec: u32) -> BigInt {
    (a * b) >> prec
}

fn hp_round_scaled(v: &BigInt, prec: u32) -> BigInt {
    let scale = BigInt::one() << prec;
    let half = BigInt::one() << (prec - 1);
    if v.is_negative() {
        -((-v + &half) / &scale)
    } else {
        (v + &half) / &scale
    }
}

#[inline]
fn bd_tick_budget(
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
    cost: u64,
) -> bool {
    if *max_ops < cost {
        *max_ops = 0;
        return false;
    }
    *max_ops -= cost;
    *tick = tick.wrapping_add(1);
    if (*tick & 63) == 0 && deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return false;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn hp_update_gso_row(
    i: usize,
    bf: &[Vec<BigInt>],
    mu: &mut [Vec<BigInt>],
    b_star: &mut [Vec<BigInt>],
    norm_sq: &mut [BigInt],
    prec: u32,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
) -> bool {
    b_star[i].clone_from(&bf[i]);
    for j in 0..i {
        if !bd_tick_budget(max_ops, deadline, tick, 1) {
            return false;
        }
        let denom = &norm_sq[j];
        if denom.is_zero() {
            mu[i][j] = BigInt::zero();
            continue;
        }
        let dot = hp_fdot(&bf[i], &b_star[j], prec);
        if dot.is_zero() {
            mu[i][j] = BigInt::zero();
            continue;
        }
        let mij = hp_fdiv(&dot, denom, prec);
        mu[i][j] = mij.clone();
        if !mij.is_zero() {
            for l in 0..bf[i].len() {
                if !b_star[j][l].is_zero() {
                    let proj = hp_fmul(&mij, &b_star[j][l], prec);
                    b_star[i][l] -= proj;
                }
            }
        }
    }
    norm_sq[i] = hp_fdot(&b_star[i], &b_star[i], prec);
    true
}

pub(super) fn lll_reduce_hp(
    basis: &[Vec<BigInt>],
    delta_num: i64,
    delta_den: i64,
    prec: u32,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> Option<Vec<Vec<BigInt>>> {
    let scale = BigInt::one() << prec;
    let delta_fixed = (BigInt::from(delta_num) * &scale) / BigInt::from(delta_den);
    let eps = BigInt::one() << (prec.saturating_sub(16));

    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    if n <= 1 {
        return Some(b);
    }
    if *max_ops == 0 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return None;
    }
    let d = b.first().map_or(0, Vec::len);
    let mut bf: Vec<Vec<BigInt>> = b
        .iter()
        .map(|row| row.iter().map(|x| x << prec).collect())
        .collect();
    let mut mu = vec![vec![BigInt::zero(); n]; n];
    let mut b_star = vec![vec![BigInt::zero(); d]; n];
    let mut norm_sq = vec![BigInt::zero(); n];
    let mut valid_gso: usize = 0;
    let mut swaps = 0usize;
    let max_swaps = 500_000usize.min((*max_ops as usize).max(1));
    let mut tick = 0u64;

    let mut k = 1usize;
    while k < n {
        if swaps >= max_swaps || !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
            return None;
        }
        while valid_gso <= k && valid_gso < n {
            if !hp_update_gso_row(
                valid_gso,
                &bf,
                &mut mu,
                &mut b_star,
                &mut norm_sq,
                prec,
                max_ops,
                deadline,
                &mut tick,
            ) {
                return None;
            }
            valid_gso += 1;
        }

        for j in (0..k).rev() {
            let q = hp_round_scaled(&mu[k][j], prec);
            if q.is_zero() {
                continue;
            }
            if !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
                return None;
            }
            let row_j = bf[j].clone();
            let exact_j = b[j].clone();
            for l in 0..d {
                if !exact_j[l].is_zero() {
                    bf[k][l] -= &q * &row_j[l];
                    b[k][l] -= &q * &exact_j[l];
                }
            }
            let q_fixed = &q << prec;
            mu[k][j] -= &q_fixed;
            for l in 0..j {
                if !mu[j][l].is_zero() {
                    let adj = hp_fmul(&q_fixed, &mu[j][l], prec);
                    mu[k][l] -= adj;
                }
            }
        }

        let mu_km1_sq = hp_fmul(&mu[k][k - 1], &mu[k][k - 1], prec);
        let factor = &delta_fixed - &mu_km1_sq;
        let rhs = hp_fmul(&factor, &norm_sq[k - 1], prec);
        if &norm_sq[k] + &eps >= rhs || (norm_sq[k - 1].is_zero() && norm_sq[k].is_zero()) {
            k += 1;
        } else {
            b.swap(k, k - 1);
            bf.swap(k, k - 1);
            swaps += 1;
            if valid_gso > k - 1 {
                valid_gso = k - 1;
            }
            if k > 1 {
                k -= 1;
            }
        }
    }

    // Exact final size-reduction pass.
    for i in 1..n {
        for j in (0..i).rev() {
            if !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
                return None;
            }
            let denom = crate::lll::vec_norm_sq(&b[j]);
            if denom.is_zero() {
                continue;
            }
            let dot: BigInt = b[i].iter().zip(&b[j]).map(|(x, y)| x * y).sum();
            let twice_dot = &dot * 2i32;
            if twice_dot.abs() > denom {
                let q = if dot.is_negative() {
                    (&twice_dot - &denom) / (&denom * 2i32)
                } else {
                    (&twice_dot + &denom) / (&denom * 2i32)
                };
                if !q.is_zero() {
                    let row_j = b[j].clone();
                    for l in 0..d {
                        b[i][l] -= &q * &row_j[l];
                    }
                }
            }
        }
    }
    Some(b)
}
