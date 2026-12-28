use crate::lll::{log2_bigint, scale_f64_pow2, vec_norm_sq, ScaledGso};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Exact matrix multiplication `A * B` for `BigInt` matrices.
pub fn mat_mul_bigint(a: &[Vec<BigInt>], b: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    let m = a.len();
    if m == 0 {
        return Vec::new();
    }
    let k = a[0].len();
    if b.is_empty() || k == 0 {
        return vec![Vec::new(); m];
    }
    let n = b[0].len();
    let mut out = vec![vec![BigInt::zero(); n]; m];
    for i in 0..m {
        for p in 0..k.min(b.len()) {
            let aip = &a[i][p];
            if aip.is_zero() {
                continue;
            }
            for j in 0..n {
                let bpj = &b[p][j];
                if !bpj.is_zero() {
                    out[i][j] += aip * bpj;
                }
            }
        }
    }
    out
}

/// Exact integer determinant of a square `BigInt` matrix via fraction-free Bareiss elimination.
/// Returns `1` for an empty `0 x 0` matrix and `0` for non-square or singular matrices.
pub fn det_bigint(a: &[Vec<BigInt>]) -> BigInt {
    let n = a.len();
    if n == 0 {
        return BigInt::one();
    }
    if a.iter().any(|row| row.len() != n) {
        return BigInt::zero();
    }
    if n == 1 {
        return a[0][0].clone();
    }

    let mut m: Vec<Vec<BigInt>> = a.to_vec();
    let mut sign = 1i32;
    let mut prev_pivot = BigInt::one();

    for k in 0..n {
        let Some(p) = (k..n).find(|&r| !m[r][k].is_zero()) else {
            return BigInt::zero();
        };
        if p != k {
            m.swap(k, p);
            sign = -sign;
        }
        let pivot = m[k][k].clone();
        for i in (k + 1)..n {
            let mik = m[i][k].clone();
            for j in (k + 1)..n {
                let num = &m[i][j] * &pivot - &mik * &m[k][j];
                m[i][j] = num / &prev_pivot;
            }
            m[i][k] = BigInt::zero();
        }
        prev_pivot = pivot;
    }

    let det = m[n - 1][n - 1].clone();
    if sign < 0 { -det } else { det }
}

/// Build the exact Gram matrix `G = B * B^T` (`m x m`).
fn gram_matrix(basis: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    let m = basis.len();
    let mut g = vec![vec![BigInt::zero(); m]; m];
    for i in 0..m {
        for j in i..m {
            let dot: BigInt = basis[i].iter().zip(&basis[j]).map(|(x, y)| x * y).sum();
            g[i][j] = dot.clone();
            g[j][i] = dot;
        }
    }
    g
}

/// Exact integer squared covolume `det(B * B^T)` via fraction-free Bareiss elimination.
/// Works for square (`m == n`), rectangular (`m < n`), and rank-deficient bases (`0`).
pub fn det_sq(basis: &[Vec<BigInt>]) -> BigInt {
    if basis.is_empty() {
        return BigInt::one();
    }
    let g = gram_matrix(basis);
    det_bigint(&g)
}

/// Base-2 logarithm of the lattice covolume `0.5 * log2(det(B * B^T))`.
/// Never overflows `f64`, even for 2048-bit bases with huge determinants.
pub fn log2_covolume(basis: &[Vec<BigInt>]) -> f64 {
    let d2 = det_sq(basis);
    if !d2.is_positive() {
        return f64::NEG_INFINITY;
    }
    0.5 * log2_bigint(&d2)
}

/// Covolume `sqrt(det(B * B^T))` computed via `BigInt` bit-scaling so large
/// determinants (e.g. `det_sq > f64::MAX` while `sqrt(det_sq) <= f64::MAX`) never overflow.
pub fn covolume(basis: &[Vec<BigInt>]) -> f64 {
    let d2 = det_sq(basis);
    if !d2.is_positive() {
        return 0.0;
    }
    let bits = d2.bits();
    if bits <= 100 {
        return d2.to_f64().unwrap_or(0.0).sqrt();
    }
    let half_shift = (bits - 100) / 2;
    let scaled = (&d2 >> (2 * half_shift)).to_f64().unwrap_or(0.0);
    scale_f64_pow2(scaled.sqrt(), half_shift as i64)
}

fn mod_pos(a: &BigInt, m: &BigInt) -> BigInt {
    let r = a % m;
    if r.is_negative() { r + m } else { r }
}

/// Exact Domich-Kannan-Trotter modulo-determinant canonical row HNF for an `n x n`
/// full-rank lattice given `det_abs = |det(basis)| > 0` (or any positive multiple of `|det|`).
pub(crate) fn hnf_mod_det(basis: &[Vec<BigInt>], det_abs: &BigInt) -> Vec<Vec<BigInt>> {
    let n = basis.first().map_or(0, Vec::len);
    if n == 0 || !det_abs.is_positive() {
        return Vec::new();
    }
    let mut m_mod = det_abs.clone();
    let mut work: Vec<Vec<BigInt>> = basis.to_vec();
    let mut h: Vec<Vec<BigInt>> = Vec::with_capacity(n);

    for col in 0..n {
        // Reduce active rows modulo m_mod in columns col..n and drop all-zero rows
        let mut next_work: Vec<Vec<BigInt>> = Vec::with_capacity(work.len() + 1);
        for mut row in work {
            let mut any_nz = false;
            for entry in &mut row[col..n] {
                if !entry.is_zero() {
                    *entry = mod_pos(entry, &m_mod);
                    if !entry.is_zero() {
                        any_nz = true;
                    }
                }
            }
            if any_nz {
                next_work.push(row);
            }
        }
        // Append virtual row m_mod * e_col (guarantees pivot divides m_mod)
        let mut v_row = vec![BigInt::zero(); n];
        v_row[col] = m_mod.clone();
        next_work.push(v_row);
        work = next_work;

        // Euclidean elimination on column `col` with modulo-m_mod reduction in trailing columns
        loop {
            let mut nz_count = 0usize;
            let mut best_idx = 0usize;
            let mut best_val: Option<&BigInt> = None;
            for (idx, row) in work.iter().enumerate() {
                if !row[col].is_zero() {
                    nz_count += 1;
                    if best_val.is_none_or(|b| row[col] < *b) {
                        best_val = Some(&row[col]);
                        best_idx = idx;
                    }
                }
            }
            if nz_count <= 1 {
                break;
            }
            work.swap(0, best_idx);
            let piv = work[0][col].clone();
            let piv_row = work[0].clone();
            for row in work.iter_mut().skip(1) {
                if !row[col].is_zero() {
                    let q = &row[col] / &piv;
                    for j in col..n {
                        if !piv_row[j].is_zero() {
                            row[j] = mod_pos(&(&row[j] - &q * &piv_row[j]), &m_mod);
                        }
                    }
                }
            }
        }

        // Extract the unique row with non-zero entry at `col`
        let piv_idx = work
            .iter()
            .position(|row| !row[col].is_zero())
            .expect("virtual row guarantees positive pivot");
        let pivot_row = work.swap_remove(piv_idx);
        let h_cc = pivot_row[col].clone();

        // Reduce rows above in `h` so 0 <= h[k][col] < h_cc
        for above in &mut h {
            if !above[col].is_zero() {
                let q = above[col].div_floor(&h_cc);
                if !q.is_zero() {
                    for j in col..n {
                        above[j] -= &q * &pivot_row[j];
                    }
                }
            }
        }

        h.push(pivot_row);
        m_mod = &m_mod / &h_cc;
    }

    h
}

/// Exact canonical row HNF for lattices containing `q * Z^n` (e.g. q-ary lattices),
/// keeping all intermediate entries strictly in `[0, q)`.
pub(crate) fn hnf_mod_q(rows: &[Vec<BigInt>], n: usize, q: &BigInt) -> Vec<Vec<BigInt>> {
    if n == 0 || !q.is_positive() {
        return Vec::new();
    }
    let mut work: Vec<Vec<BigInt>> = rows.to_vec();
    let mut h: Vec<Vec<BigInt>> = Vec::with_capacity(n);

    for col in 0..n {
        let mut next_work: Vec<Vec<BigInt>> = Vec::with_capacity(work.len() + 1);
        for mut row in work {
            let mut any_nz = false;
            for entry in &mut row[col..n] {
                if !entry.is_zero() {
                    *entry = mod_pos(entry, q);
                    if !entry.is_zero() {
                        any_nz = true;
                    }
                }
            }
            if any_nz {
                next_work.push(row);
            }
        }
        let mut v_row = vec![BigInt::zero(); n];
        v_row[col] = q.clone();
        next_work.push(v_row);
        work = next_work;

        loop {
            let mut nz_count = 0usize;
            let mut best_idx = 0usize;
            let mut best_val: Option<&BigInt> = None;
            for (idx, row) in work.iter().enumerate() {
                if !row[col].is_zero() {
                    nz_count += 1;
                    if best_val.is_none_or(|b| row[col] < *b) {
                        best_val = Some(&row[col]);
                        best_idx = idx;
                    }
                }
            }
            if nz_count <= 1 {
                break;
            }
            work.swap(0, best_idx);
            let piv = work[0][col].clone();
            let piv_row = work[0].clone();
            for row in work.iter_mut().skip(1) {
                if !row[col].is_zero() {
                    let q_div = &row[col] / &piv;
                    for j in col..n {
                        if !piv_row[j].is_zero() {
                            row[j] = mod_pos(&(&row[j] - &q_div * &piv_row[j]), q);
                        }
                    }
                }
            }
        }

        let piv_idx = work
            .iter()
            .position(|row| !row[col].is_zero())
            .expect("q * e_col guarantees positive pivot");
        let pivot_row = work.swap_remove(piv_idx);
        let h_cc = pivot_row[col].clone();

        for above in &mut h {
            if !above[col].is_zero() {
                let q_div = above[col].div_floor(&h_cc);
                if !q_div.is_zero() {
                    for j in col..n {
                        above[j] -= &q_div * &pivot_row[j];
                    }
                }
            }
        }

        h.push(pivot_row);
    }

    h
}

/// Canonical row Hermite Normal Form (upper-triangular / row-echelon):
/// - Strictly positive pivots `h[i][p_i] > 0` with `p_0 < p_1 < ... < p_{r-1}`
/// - For every `k < i`: `0 <= h[k][p_i] < h[i][p_i]`
/// - Zero rows stripped.
///
/// Works for full-rank square (`m == n`), rectangular (`m < n`), and rank-deficient
/// generating sets (`m > rank`, e.g. `[[6], [10]] -> [[2]]`).
pub fn hnf(basis: &[Vec<BigInt>]) -> Vec<Vec<BigInt>> {
    if basis.is_empty() {
        return Vec::new();
    }
    let n = basis[0].len();
    if n == 0 {
        return Vec::new();
    }

    // Fast exact Domich-Kannan-Trotter modulo-determinant path for square full-rank bases
    if basis.len() == n && n >= 2 {
        let d = det_bigint(basis).abs();
        if d.is_positive() {
            return hnf_mod_det(basis, &d);
        }
    }

    // General exact Euclidean column-pivot HNF for rectangular / rank-deficient / 1x1 inputs
    let mut rows: Vec<Vec<BigInt>> = basis
        .iter()
        .filter(|r| r.iter().any(|x| !x.is_zero()))
        .cloned()
        .collect();
    if rows.is_empty() {
        return Vec::new();
    }

    let mut r = 0usize;
    for col in 0..n {
        if r >= rows.len() {
            break;
        }
        loop {
            let mut nz_count = 0usize;
            let mut best_idx = r;
            let mut best_abs: Option<BigInt> = None;
            for (i, row) in rows.iter().enumerate().skip(r) {
                if !row[col].is_zero() {
                    nz_count += 1;
                    let a = row[col].abs();
                    if best_abs.as_ref().is_none_or(|b| a < *b) {
                        best_abs = Some(a);
                        best_idx = i;
                    }
                }
            }
            if nz_count == 0 {
                break;
            }
            rows.swap(r, best_idx);
            if rows[r][col].is_negative() {
                for entry in &mut rows[r][col..n] {
                    *entry = -entry.clone();
                }
            }
            if nz_count == 1 {
                break;
            }
            let piv = rows[r][col].clone();
            let piv_row = rows[r].clone();
            for row in rows.iter_mut().skip(r + 1) {
                if !row[col].is_zero() {
                    let q = row[col].div_floor(&piv);
                    if !q.is_zero() {
                        for j in col..n {
                            row[j] -= &q * &piv_row[j];
                        }
                    }
                }
            }
        }

        if !rows[r][col].is_zero() {
            let piv = rows[r][col].clone();
            let piv_row = rows[r].clone();
            for above in &mut rows[0..r] {
                if !above[col].is_zero() {
                    let q = above[col].div_floor(&piv);
                    if !q.is_zero() {
                        for j in col..n {
                            above[j] -= &q * &piv_row[j];
                        }
                    }
                }
            }
            r += 1;
        }
    }

    rows.truncate(r);
    rows
}

/// Rank of the lattice generated by `basis` (number of non-zero rows in its canonical HNF).
pub fn lattice_rank(basis: &[Vec<BigInt>]) -> usize {
    hnf(basis).len()
}

/// Returns `true` iff `basis` is non-empty and its rows are linearly independent (`rank == basis.len()`).
pub fn is_full_rank(basis: &[Vec<BigInt>]) -> bool {
    !basis.is_empty() && lattice_rank(basis) == basis.len()
}

/// Exact lattice equality check (`hnf(b1) == hnf(b2)`).
pub fn lattices_equal(b1: &[Vec<BigInt>], b2: &[Vec<BigInt>]) -> bool {
    hnf(b1) == hnf(b2)
}

/// Exact lattice membership test: returns `true` iff `v = z * basis` for some integer vector `z`.
/// Handles square, rectangular (`m < n`), rank-deficient (`m > rank`), and zero vectors.
pub fn contains(basis: &[Vec<BigInt>], v: &[BigInt]) -> bool {
    if basis.is_empty() {
        return v.iter().all(|x| x.is_zero());
    }
    let n = basis[0].len();
    if v.len() != n {
        return false;
    }
    let h = hnf(basis);
    let mut rem = v.to_vec();

    for h_row in &h {
        let Some(p) = h_row.iter().position(|x| !x.is_zero()) else {
            continue;
        };
        let (q, r) = rem[p].div_rem(&h_row[p]);
        if !r.is_zero() {
            return false;
        }
        if !q.is_zero() {
            for j in p..n {
                rem[j] -= &q * &h_row[j];
            }
        }
    }

    rem.iter().all(|x| x.is_zero())
}

/// Unscaled Gram-Schmidt orthogonalization `(mu, b_star, norm_sq)` computed via
/// internal exponent-scaled Modified Gram-Schmidt so huge inputs never produce `NaN`.
pub fn gram_schmidt(basis: &[Vec<BigInt>]) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<f64>) {
    let n = basis.len();
    let d = basis.first().map_or(0, Vec::len);
    let gso = ScaledGso::compute(basis);

    let mut mu = vec![vec![0.0f64; n]; n];
    let mut b_star = vec![vec![0.0f64; d]; n];
    let mut norm_sq = vec![0.0f64; n];

    for i in 0..n {
        mu[i][i] = 1.0;
        for j in 0..i {
            mu[i][j] = gso.mu_f64(i, j);
        }
        if !gso.is_zero[i] {
            for l in 0..d {
                let u = gso.unit_b_star[i][l];
                if u != 0.0 {
                    b_star[i][l] = scale_f64_pow2(u * gso.norm_mant[i], gso.norm_exp[i]);
                }
            }
            norm_sq[i] = scale_f64_pow2(gso.norm_mant[i] * gso.norm_mant[i], 2 * gso.norm_exp[i]);
        }
    }

    (mu, b_star, norm_sq)
}

/// Exact integer scaled dual basis `(dual_rows, scale_denom)` satisfying
/// `dual_rows * basis^T == scale_denom * I_m` with `scale_denom > 0`, where
/// `dual_rows = scale_denom * (B * B^T)^{-1} * B` reduced by the global `gcd`.
///
/// Computed via fraction-free Bareiss Gauss-Jordan on `[B * B^T | I_m]`.
/// Returns `(vec![], 0)` if `basis` is empty or rank-deficient.
pub fn dual_scaled(basis: &[Vec<BigInt>]) -> (Vec<Vec<BigInt>>, BigInt) {
    let m = basis.len();
    if m == 0 {
        return (Vec::new(), BigInt::zero());
    }
    let g = gram_matrix(basis);
    let cols = 2 * m;
    let mut aug = vec![vec![BigInt::zero(); cols]; m];
    for i in 0..m {
        for j in 0..m {
            aug[i][j] = g[i][j].clone();
        }
        aug[i][m + i] = BigInt::one();
    }

    let mut prev_pivot = BigInt::one();
    for k in 0..m {
        let Some(p) = (k..m).find(|&r| !aug[r][k].is_zero()) else {
            return (Vec::new(), BigInt::zero());
        };
        if p != k {
            aug.swap(k, p);
        }
        let pivot = aug[k][k].clone();
        for i in 0..m {
            if i == k {
                continue;
            }
            let mik = aug[i][k].clone();
            for j in 0..cols {
                if j == k {
                    continue;
                }
                let num = &aug[i][j] * &pivot - &mik * &aug[k][j];
                aug[i][j] = num / &prev_pivot;
            }
            aug[i][k] = BigInt::zero();
        }
        prev_pivot = pivot;
    }

    let mut denom = prev_pivot;
    if denom.is_zero() {
        return (Vec::new(), BigInt::zero());
    }
    let neg_denom = denom.is_negative();
    if neg_denom {
        denom = -denom;
    }

    let adj_g: Vec<Vec<BigInt>> = aug
        .into_iter()
        .map(|row| {
            row[m..cols]
                .iter()
                .map(|x| if neg_denom { -x } else { x.clone() })
                .collect()
        })
        .collect();

    let mut dual_rows = mat_mul_bigint(&adj_g, basis);

    // Divide denom and all entries of dual_rows by their global GCD
    let mut g_all = denom.clone();
    for row in &dual_rows {
        for x in row {
            if !x.is_zero() {
                g_all = g_all.gcd(&x.abs());
                if g_all.is_one() {
                    break;
                }
            }
        }
        if g_all.is_one() {
            break;
        }
    }

    if g_all > BigInt::one() {
        denom /= &g_all;
        for row in &mut dual_rows {
            for x in row {
                *x /= &g_all;
            }
        }
    }

    (dual_rows, denom)
}

/// Exact `ln(V_m)` where `V_m = pi^(m/2) / Gamma(m/2 + 1)` is the volume of the
/// `m`-dimensional Euclidean unit ball.
fn ln_unit_ball_volume(m: usize) -> f64 {
    let pi = std::f64::consts::PI;
    let ln_gamma = if m.is_multiple_of(2) {
        let k = m / 2;
        (1..=k).map(|i| (i as f64).ln()).sum::<f64>()
    } else {
        let k = m / 2;
        0.5 * pi.ln() + (0..=k).map(|i| (i as f64 + 0.5).ln()).sum::<f64>()
    };
    0.5 * (m as f64) * pi.ln() - ln_gamma
}

/// Gaussian heuristic estimate for the shortest non-zero vector length:
/// `GH(L) = (covolume(L) / V_m)^(1/m)` using the exact `m`-ball volume `V_m`.
pub fn gaussian_heuristic(basis: &[Vec<BigInt>]) -> f64 {
    let m = basis.len();
    if m == 0 {
        return 0.0;
    }
    let log2_covol = log2_covolume(basis);
    if !log2_covol.is_finite() {
        return 0.0;
    }
    let ln_covol = log2_covol * std::f64::consts::LN_2;
    let ln_vm = ln_unit_ball_volume(m);
    ((ln_covol - ln_vm) / (m as f64)).exp()
}

/// Root Hermite factor `(||b_0||_2 / covolume^(1/m))^(1/m)`.
pub fn root_hermite_factor(basis: &[Vec<BigInt>]) -> f64 {
    let m = basis.len();
    if m == 0 {
        return 0.0;
    }
    let b0_sq = vec_norm_sq(&basis[0]);
    if !b0_sq.is_positive() {
        return 0.0;
    }
    let log2_b0 = 0.5 * log2_bigint(&b0_sq);
    let log2_covol = log2_covolume(basis);
    if !log2_covol.is_finite() {
        return 0.0;
    }
    let log2_rhf = (log2_b0 - log2_covol / (m as f64)) / (m as f64);
    2.0f64.powf(log2_rhf)
}

/// Orthogonality defect `(prod_i ||b_i||_2) / covolume` (`>= 1.0`, equal to `1.0` for orthogonal bases).
pub fn orthogonality_defect(basis: &[Vec<BigInt>]) -> f64 {
    if basis.is_empty() {
        return 1.0;
    }
    let log2_covol = log2_covolume(basis);
    if !log2_covol.is_finite() {
        return f64::INFINITY;
    }
    let mut log2_prod = 0.0f64;
    for row in basis {
        let nsq = vec_norm_sq(row);
        if !nsq.is_positive() {
            return 0.0;
        }
        log2_prod += 0.5 * log2_bigint(&nsq);
    }
    2.0f64.powf(log2_prod - log2_covol)
}
