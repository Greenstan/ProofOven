use super::bpoly::{bpoly_eval_x, bpoly_resultant_y, upoly_to_bpoly, BPoly};
use super::hp_lll::lll_reduce_hp;
use super::roots::find_pos_int_roots_zpoly;
use super::upoly::{mono_eval, pow_f, upoly_add_term, upoly_mul_unravel, upoly_scale, Mono, UPoly};
use super::zpoly::{zpoly_gcd, ZPoly};
use crate::rsa_audit::RsaFactorsWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

fn round_div_nearest(num: &BigInt, den: &BigInt) -> Option<BigInt> {
    if den.is_zero() {
        return None;
    }
    let (n, d) = if den.is_negative() {
        (-num, -den)
    } else {
        (num.clone(), den.clone())
    };
    let half: BigInt = &d / BigInt::from(2);
    if n.is_negative() {
        Some(-((-n + half) / d))
    } else {
        Some((n + half) / d)
    }
}

/// Strictly verify `p + q = s`, `p * q = n`, `1 < p, q < n`, and `e * d == 1 (mod phi(n))`.
fn factor_from_pq_sum(s: &BigInt, n: &BigInt, e: &BigInt) -> Option<RsaFactorsWitness> {
    if !s.is_positive() {
        return None;
    }
    let disc = s * s - BigInt::from(4) * n;
    if disc.is_negative() {
        return None;
    }
    let root = disc.sqrt();
    if &root * &root != disc {
        return None;
    }
    if ((s + &root) % 2u32) != BigInt::zero() {
        return None;
    }
    let p = (s + &root) / 2u32;
    let q = (s - &root) / 2u32;
    if p > BigInt::one() && q > BigInt::one() && &p * &q == *n {
        let phi = (&p - BigInt::one()) * (&q - BigInt::one());
        let eg = e.extended_gcd(&phi);
        if !eg.gcd.is_one() {
            return None;
        }
        let mut d = eg.x % &phi;
        if d.is_negative() {
            d += &phi;
        }
        if (e * &d) % &phi == BigInt::one() {
            return Some(RsaFactorsWitness { p, q, d });
        }
    }
    None
}

/// Given a linear polynomial `a*u + b*x` that vanishes at the Boneh–Durfee
/// root, recover `y0 = -(p+q)` as the nearest integer to `-b/a` (since
/// `u0/x0 = y0 + 1/x0`) and verify the resulting RSA factorization.
fn factor_from_linear_relation(
    a: &BigInt,
    b: &BigInt,
    n: &BigInt,
    e: &BigInt,
) -> Option<RsaFactorsWitness> {
    if a.is_zero() {
        return None;
    }
    let y_est = round_div_nearest(&(-b), a)?;
    for delta in [0i32, -1, 1] {
        let y0 = &y_est + BigInt::from(delta);
        if !y0.is_negative() {
            continue;
        }
        if let Some(w) = factor_from_pq_sum(&(-y0), n, e) {
            return Some(w);
        }
    }
    None
}

/// Attempt to recover RSA factors given candidate `x0 = k` (where `e*d = 1 + k*(N+1-(p+q))`).
fn try_candidate_x0(
    k: &BigInt,
    p1: &[ZPoly],
    p2: Option<&[ZPoly]>,
    n: &BigInt,
    e: &BigInt,
    a_param: &BigInt,
    y_bound: &BigInt,
) -> Option<RsaFactorsWitness> {
    if !k.is_positive() {
        return None;
    }
    // 1. Direct modular congruence: k * (p + q) == k * (N + 1) + 1 (mod e)
    let eg = k.extended_gcd(e);
    if eg.gcd.is_one() {
        let mut k_inv = eg.x % e;
        if k_inv.is_negative() {
            k_inv += e;
        }
        let mut s_mod = ((k * a_param + BigInt::one()) * &k_inv) % e;
        if s_mod.is_negative() {
            s_mod += e;
        }
        // Handle rare cases where p + q >= e by checking s_mod + j*e within y_bound
        if let Some(w) = factor_from_pq_sum(&s_mod, n, e) {
            return Some(w);
        }
        if s_mod.is_zero() && e <= y_bound {
            let mut s = e.clone();
            for _ in 0..4 {
                if let Some(w) = factor_from_pq_sum(&s, n, e) {
                    return Some(w);
                }
                s += e;
            }
        }
    }

    // 2. Exact substitution x = k into P(x, y) and rooting in y0 = -s in [-y_bound, -1].
    let q1 = bpoly_eval_x(p1, k);
    let target_y = if let Some(p2_bp) = p2 {
        let q2 = bpoly_eval_x(p2_bp, k);
        let g = zpoly_gcd(&q1, &q2);
        if g.len() >= 2 { g } else { q1 }
    } else {
        q1
    };
    if target_y.len() >= 2 {
        // Flip y -> -s so positive roots give s = p + q in [1, y_bound].
        let flipped: ZPoly = target_y
            .iter()
            .enumerate()
            .map(|(j, c)| if j % 2 == 1 { -c } else { c.clone() })
            .collect();
        for s in find_pos_int_roots_zpoly(&flipped, y_bound) {
            if let Some(w) = factor_from_pq_sum(&s, n, e) {
                return Some(w);
            }
        }
    }
    None
}

/// Attempt a Boneh–Durfee attack for `d < N^delta` using Herrmann–May unravelled
/// linearization lattice parameters `(m, t)`. Returns independently verified RSA factors.
pub fn boneh_durfee_factor(
    n: &BigInt,
    e: &BigInt,
    delta: f64,
    m: usize,
    t: usize,
    max_ops: &mut u64,
) -> Option<RsaFactorsWitness> {
    boneh_durfee_factor_with_deadline(n, e, delta, m, t, max_ops, None)
}

/// Attempt a Boneh–Durfee attack for `d < N^delta` with both an operation budget
/// (`max_ops`, strictly accounted inside `lll_reduce_hp`) and an optional wall-clock
/// `deadline`. Returns independently verified RSA factors, or `None` if exhausted.
pub fn boneh_durfee_factor_with_deadline(
    n: &BigInt,
    e: &BigInt,
    delta: f64,
    m: usize,
    t: usize,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> Option<RsaFactorsWitness> {
    if n <= &BigInt::one() || e <= &BigInt::one() || !delta.is_finite() || delta <= 0.0 || m == 0 {
        return None;
    }
    if *max_ops == 0 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return None;
    }
    // Tight non-power-of-two bounds:
    //   x = k = (e*d - 1) / phi(N) <= e * N^(delta - 1) * (1 + o(1))
    //   |y| = p + q <= 2.5 * sqrt(N) (covers primes up to 4:1 imbalance)
    let log2_x = crate::lll::log2_bigint(e) + (delta - 1.0) * crate::lll::log2_bigint(n) + 0.15;
    let x_exp = log2_x.floor().max(1.0).min(2048.0) as i64;
    let x_frac = (log2_x - (x_exp as f64)).clamp(0.0, 1.0);
    let x_bound = crate::lll::round_scaled_f64_to_bigint(2.0f64.powf(x_frac), x_exp)
        .max(BigInt::from(2u32));
    let y_bound = ((n.sqrt() * BigInt::from(5u32)) / BigInt::from(2u32)) + BigInt::one();
    let a_param = n + BigInt::one();
    let u_bound = &x_bound * &y_bound + BigInt::one();

    // f_lin = u + A * x
    let mut f_lin = UPoly::new();
    upoly_add_term(&mut f_lin, (1, 0, 0), BigInt::one());
    upoly_add_term(&mut f_lin, (0, 1, 0), a_param.clone());

    let mut f_pows: Vec<UPoly> = Vec::with_capacity(m + 1);
    let mut one_poly = UPoly::new();
    upoly_add_term(&mut one_poly, (0, 0, 0), BigInt::one());
    f_pows.push(one_poly);
    for k in 1..=m {
        let next = upoly_mul_unravel(&f_pows[k - 1], &f_lin);
        f_pows.push(next);
    }

    let mut shifts: Vec<UPoly> = Vec::new();
    for k in 0..=m {
        let mult = pow_f(e, m - k);
        for i in 0..=(m - k) {
            let mut x_mono = UPoly::new();
            upoly_add_term(&mut x_mono, (0, i, 0), BigInt::one());
            let shifted = upoly_mul_unravel(&x_mono, &f_pows[k]);
            shifts.push(upoly_scale(&shifted, &mult));
        }
    }
    if t > 0 {
        for j in 1..=t {
            // Ceiling start ensures strictly improving diagonal margin across y-shifts.
            let start = ((m * j) + t - 1) / t;
            let start = start.max(j).min(m);
            for k in start..=m {
                let mult = pow_f(e, m - k);
                let mut y_mono = UPoly::new();
                upoly_add_term(&mut y_mono, (0, 0, j), BigInt::one());
                let shifted = upoly_mul_unravel(&y_mono, &f_pows[k]);
                shifts.push(upoly_scale(&shifted, &mult));
            }
        }
    }

    let mut monos: Vec<Mono> = Vec::new();
    for sh in &shifts {
        for mkey in sh.keys() {
            if !monos.contains(mkey) {
                monos.push(*mkey);
            }
        }
    }
    // Order by (y_pow, u_pow, x_pow) so the shift matrix is strictly lower-triangular.
    monos.sort_by_key(|&(u, x, y)| (y, u, x));
    let rows = shifts.len();
    let cols = monos.len();
    if rows == 0 || cols == 0 || cols > 160 {
        return None;
    }
    let estimated = (rows as u64)
        .saturating_mul(cols as u64)
        .saturating_mul((cols as u64).max(1))
        .saturating_mul(2);
    if *max_ops < estimated {
        return None;
    }
    *max_ops -= estimated;

    let scales: Vec<BigInt> = monos
        .iter()
        .map(|&mkey| mono_eval(mkey, &x_bound, &y_bound, &u_bound))
        .collect();
    let mut basis: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); cols]; rows];
    for (r, sh) in shifts.iter().enumerate() {
        for (mkey, coeff) in sh {
            if let Some(c) = monos.iter().position(|x| x == mkey) {
                basis[r][c] = coeff * &scales[c];
            }
        }
    }

    let prec = 320u32.max((cols as u32) * 20).min(1280);
    let reduced = lll_reduce_hp(&basis, 99, 100, prec, max_ops, deadline)?;

    // Sort reduced rows by squared Euclidean norm ascending.
    let mut row_order: Vec<(BigInt, usize)> = reduced
        .iter()
        .enumerate()
        .map(|(i, row)| (crate::lll::vec_norm_sq(row), i))
        .collect();
    row_order.sort_by(|a, b| a.0.cmp(&b.0));

    let em = pow_f(e, m);
    let em_sq = &em * &em;

    // Extract unscaled polynomials from short rows; check linear fast path and collect bivariate polys.
    let mut bpolys: Vec<BPoly> = Vec::new();
    let mut lin_vecs: Vec<(BigInt, BigInt)> = Vec::new();
    for (norm_sq, idx) in &row_order {
        let row = &reduced[*idx];
        if norm_sq.is_zero() {
            continue;
        }
        let mut up = UPoly::new();
        let mut exact_unscale = true;
        for (c, &mkey) in monos.iter().enumerate() {
            if row[c].is_zero() {
                continue;
            }
            if scales[c].is_zero() || !(&row[c] % &scales[c]).is_zero() {
                exact_unscale = false;
                break;
            }
            upoly_add_term(&mut up, mkey, &row[c] / &scales[c]);
        }
        if !exact_unscale || up.is_empty() {
            continue;
        }

        // Fast path: homogeneous degree-1 relation `a*u + b*x` (Wiener regime).
        let mut a_lin: Option<BigInt> = None;
        let mut b_lin: Option<BigInt> = None;
        let mut linear_ok = true;
        for (mkey, coeff) in &up {
            match *mkey {
                (1, 0, 0) => a_lin = Some(coeff.clone()),
                (0, 1, 0) => b_lin = Some(coeff.clone()),
                _ => {
                    linear_ok = false;
                    break;
                }
            }
        }
        if linear_ok
            && let (Some(a), Some(b)) = (&a_lin, &b_lin)
        {
            if let Some(w) = factor_from_linear_relation(a, b, n, e) {
                return Some(w);
            }
            if lin_vecs.len() < 4 {
                lin_vecs.push((a.clone(), b.clone()));
            }
        }

        // Only consider bivariate polynomials from rows meeting Howgrave-Graham (norm < e^m).
        if *norm_sq >= em_sq {
            continue;
        }

        let bp = upoly_to_bpoly(&up);
        if bp.is_empty() {
            continue;
        }
        // Univariate polynomial directly in x (deg_y == 0)
        if bp.len() == 1 {
            if bp[0].len() >= 2 {
                for x0 in find_pos_int_roots_zpoly(&bp[0], &x_bound) {
                    if let Some(w) = try_candidate_x0(&x0, &bp, None, n, e, &a_param, &y_bound) {
                        return Some(w);
                    }
                }
            }
            continue;
        }
        if !bpolys.contains(&bp) {
            bpolys.push(bp);
            if bpolys.len() >= 10 {
                break;
            }
        }
    }

    // Check simple +/- combinations of short degree-1 vectors (handles Wiener-boundary aspect flips).
    for i in 0..lin_vecs.len() {
        for j in (i + 1)..lin_vecs.len() {
            let (a1, b1) = &lin_vecs[i];
            let (a2, b2) = &lin_vecs[j];
            for (ca, cb) in [(a1 + a2, b1 + b2), (a1 - a2, b1 - b2)] {
                if let Some(w) = factor_from_linear_relation(&ca, &cb, n, e) {
                    return Some(w);
                }
            }
        }
    }

    // Compute exact resultants Res_y(P_i, P_j) in Z[x] over pairs of independent short polynomials.
    let mut pairs_tried = 0usize;
    for i in 0..bpolys.len() {
        for j in (i + 1)..bpolys.len() {
            if pairs_tried >= 24 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
                return None;
            }
            pairs_tried += 1;
            let res = bpoly_resultant_y(&bpolys[i], &bpolys[j]);
            if res.len() < 2 {
                continue;
            }
            for x0 in find_pos_int_roots_zpoly(&res, &x_bound) {
                if let Some(w) = try_candidate_x0(
                    &x0,
                    &bpolys[i],
                    Some(&bpolys[j]),
                    n,
                    e,
                    &a_param,
                    &y_bound,
                ) {
                    return Some(w);
                }
            }
        }
    }

    None
}
