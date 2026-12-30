use crate::structure::{hnf_mod_det, hnf_mod_q};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

fn mod_pos(a: &BigInt, q: &BigInt) -> BigInt {
    let r = a % q;
    if r.is_negative() { r + q } else { r }
}

/// Construct the canonical full-rank `n x n` HNF basis of the q-ary orthogonal lattice
/// `Lambda_q^perp(A) = { x in Z^n : A * x = 0 (mod q) }` for any `k x n` integer matrix `A`
/// and modulus `q >= 2` (prime or composite, arbitrary rank / non-invertible leading block).
pub fn q_ary_perp(a_rows: &[Vec<BigInt>], q: &BigInt) -> Result<Vec<Vec<BigInt>>, String> {
    if q < &BigInt::from(2) {
        return Err("modulus q must be >= 2".to_string());
    }
    if a_rows.is_empty() {
        return Err("matrix A must not be empty".to_string());
    }
    let k = a_rows.len();
    let n = a_rows[0].len();
    if n == 0 || a_rows.iter().any(|r| r.len() != n) {
        return Err("matrix A must be rectangular with positive column count".to_string());
    }

    // Build the (n + k) x (k + n) matrix:
    //   W = [ A^T (mod q) | I_n ]
    //       [ q * I_k     |  0  ]
    // Notice |det(W)| = q^k exactly. Rows of HNF(W) with zeros in the first k columns
    // form the exact canonical n x n HNF basis of Lambda_q^perp(A).
    let dim = k + n;
    let mut w = vec![vec![BigInt::zero(); dim]; dim];
    for j in 0..n {
        for i in 0..k {
            w[j][i] = mod_pos(&a_rows[i][j], q);
        }
        w[j][k + j] = BigInt::one();
    }
    for i in 0..k {
        w[n + i][i] = q.clone();
    }

    let det_w = q.pow(k as u32);
    let h = hnf_mod_det(&w, &det_w);

    let mut perp = Vec::with_capacity(n);
    for row in h {
        if row[0..k].iter().all(|x| x.is_zero()) {
            perp.push(row[k..dim].to_vec());
        }
    }
    if perp.len() != n {
        return Err(format!(
            "internal error: expected {n} rows in Lambda_q^perp, got {}",
            perp.len()
        ));
    }
    Ok(perp)
}

/// Construct the canonical full-rank `m x m` HNF basis of the q-ary image lattice
/// `Lambda_q(A) = { y in Z^m : exists s in Z^n, y = A * s (mod q) }` for an `m x n`
/// integer matrix `A` and modulus `q >= 2`.
pub fn q_ary_image(a_rows: &[Vec<BigInt>], q: &BigInt) -> Result<Vec<Vec<BigInt>>, String> {
    if q < &BigInt::from(2) {
        return Err("modulus q must be >= 2".to_string());
    }
    if a_rows.is_empty() {
        return Err("matrix A must not be empty".to_string());
    }
    let m = a_rows.len();
    let n = a_rows[0].len();
    if n == 0 || a_rows.iter().any(|r| r.len() != n) {
        return Err("matrix A must be rectangular with positive column count".to_string());
    }

    // Generators are the columns of A (rows of A^T) together with q * I_m.
    let mut gens = vec![vec![BigInt::zero(); m]; n];
    for i in 0..m {
        for j in 0..n {
            gens[j][i] = mod_pos(&a_rows[i][j], q);
        }
    }
    Ok(hnf_mod_q(&gens, m, q))
}

/// Construct the `2N x 2N` HPS98 NTRU public lattice `[[I_N, H_circ], [0, q * I_N]]`,
/// where `H_circ[i][j] = h[(j - i) mod N] mod q` is the cyclic convolution matrix
/// for `Z[x] / (x^N - 1)`.
///
/// Any `(f, g)` satisfying `f * h = g (mod q)` in `Z[x] / (x^N - 1)` lies in the row-span
/// of this lattice as `(f, -k) * B = (f, g)`.
pub fn ntru_lattice(h: &[BigInt], q: &BigInt) -> Result<Vec<Vec<BigInt>>, String> {
    if q < &BigInt::from(2) {
        return Err("modulus q must be >= 2".to_string());
    }
    let n = h.len();
    if n == 0 {
        return Err("public key polynomial h must not be empty".to_string());
    }
    let h_mod: Vec<BigInt> = h.iter().map(|c| mod_pos(c, q)).collect();
    let dim = 2 * n;
    let mut basis = vec![vec![BigInt::zero(); dim]; dim];

    for i in 0..n {
        basis[i][i] = BigInt::one();
        for j in 0..n {
            basis[i][n + j] = h_mod[(j + n - i) % n].clone();
        }
    }
    for i in 0..n {
        basis[n + i][n + i] = q.clone();
    }

    Ok(basis)
}

/// Construct the CJLOSS (1992) subset-sum / knapsack lattice:
/// - When `sum(weights) != 2 * target_sum`, returns the standard square `(n+1) x (n+1)` matrix:
///   - Rows `0..n`: `[0, ..., 2, ..., 0, N_scale * w_i]`
///   - Row `n`: `[-1, ..., -1, -N_scale * target_sum]`
///   whose determinant is `N_scale * 2^(n-1) * (sum(weights) - 2 * target_sum) != 0`.
/// - When `sum(weights) == 2 * target_sum` (balanced / partition instance, including all-zero
///   inputs where the square CJLOSS matrix is singular), appends a Kannan-style sentinel column
///   `[0, ..., 0, 1]^T` yielding a full-row-rank `(n+1) x (n+2)` lattice (`det_sq >= 2^(2n) > 0`).
///
/// In both cases, a binary solution `x in {0, 1}^n` with `sum x_i * w_i == target_sum` produces
/// `(2*x_0 - 1, ..., 2*x_{n-1} - 1, 0)` (with trailing `1` in the balanced augmented case).
pub fn knapsack_lattice(weights: &[BigInt], target_sum: &BigInt) -> Result<Vec<Vec<BigInt>>, String> {
    let n = weights.len();
    if n == 0 {
        return Err("weights must not be empty".to_string());
    }
    let weight_sum: BigInt = weights.iter().sum();
    let is_balanced = weight_sum == target_sum * BigInt::from(2);
    let n_scale = BigInt::from(((n as f64).sqrt().ceil() as u64) + 1);
    let cols = if is_balanced { n + 2 } else { n + 1 };
    let mut basis = vec![vec![BigInt::zero(); cols]; n + 1];

    for i in 0..n {
        basis[i][i] = BigInt::from(2);
        basis[i][n] = &n_scale * &weights[i];
    }
    for j in 0..n {
        basis[n][j] = BigInt::from(-1);
    }
    basis[n][n] = -&n_scale * target_sum;
    if is_balanced {
        basis[n][n + 1] = BigInt::one();
    }

    Ok(basis)
}

/// Construct the `(m+1) x (n+1)` Kannan CVP-to-SVP embedding lattice `[[B, 0], [target, weight]]`.
pub fn kannan_embedding(
    basis: &[Vec<BigInt>],
    target: &[BigInt],
    weight: &BigInt,
) -> Result<Vec<Vec<BigInt>>, String> {
    if basis.is_empty() {
        return Err("basis must not be empty".to_string());
    }
    let m = basis.len();
    let n = basis[0].len();
    if n == 0 || basis.iter().any(|r| r.len() != n) {
        return Err("basis must be rectangular with positive dimension".to_string());
    }
    if target.len() != n {
        return Err("target dimension must match basis column dimension".to_string());
    }
    if weight.is_zero() {
        return Err("Kannan embedding weight must be non-zero".to_string());
    }

    let mut emb = Vec::with_capacity(m + 1);
    for row in basis {
        let mut r = Vec::with_capacity(n + 1);
        r.extend_from_slice(row);
        r.push(BigInt::zero());
        emb.push(r);
    }
    let mut last = Vec::with_capacity(n + 1);
    last.extend_from_slice(target);
    last.push(weight.clone());
    emb.push(last);

    Ok(emb)
}

/// Construct the `(d+2) x (d+2)` Hidden Number Problem (HNP) Kannan-embedded lattice
/// from `(t_i, u_i, leaked_bits)` tuples, matching `hnp.rs`:
/// `k_i = (t_i * secret + u_i) mod q` with `0 <= k_i < 2^(q.bits() - leaked_bits)`.
///
/// The target short vector has last two coordinates `(±2 * secret, ±2 * q)`.
pub fn hnp_lattice(
    q: &BigInt,
    samples: &[(BigInt, BigInt, u32)],
) -> Result<Vec<Vec<BigInt>>, String> {
    if q <= &BigInt::one() {
        return Err("modulus q must be > 1".to_string());
    }
    if samples.is_empty() {
        return Err("samples must not be empty".to_string());
    }
    let q_bits = q.bits() as usize;
    let d = samples.len();
    let dim = d + 2;
    let mut basis = vec![vec![BigInt::zero(); dim]; dim];

    for (i, (t_i, u_i, leaked_bits)) in samples.iter().enumerate() {
        let ell = *leaked_bits as usize;
        if ell == 0 || ell >= q_bits {
            return Err(format!(
                "leaked_bits ({ell}) must be in 1..{q_bits} for sample {i}"
            ));
        }
        let scale = BigInt::one() << (ell + 1);
        let half_b = BigInt::one() << (q_bits - ell - 1);

        basis[i][i] = q * &scale;
        basis[d][i] = mod_pos(t_i, q) * &scale;
        basis[d + 1][i] = mod_pos(&(u_i - &half_b), q) * &scale;
    }

    basis[d][d] = BigInt::from(2);
    basis[d + 1][d + 1] = q * BigInt::from(2);

    Ok(basis)
}
