use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

/// Squared Euclidean norm of an integer vector.
pub fn vec_norm_sq(v: &[BigInt]) -> BigInt {
    v.iter().fold(BigInt::zero(), |acc, x| acc + x * x)
}

/// Convert a single BigInt row to scaled `f64` entries (divided by `2^shift`).
fn row_to_scaled_f64(row: &[BigInt], shift: u64) -> Vec<f64> {
    row.iter()
        .map(|x| {
            if shift == 0 {
                x.to_f64().unwrap_or(0.0)
            } else {
                (x >> shift).to_f64().unwrap_or(0.0)
            }
        })
        .collect()
}

/// Convert a BigInt matrix to scaled `f64` rows (divided by `2^shift`) so
/// 256–2048-bit bases never overflow `f64::MAX` during Gram-Schmidt.
fn basis_to_scaled_f64_with_shift(b: &[Vec<BigInt>]) -> (Vec<Vec<f64>>, u64) {
    let max_bits = b
        .iter()
        .flat_map(|r| r.iter())
        .map(|x| x.bits())
        .max()
        .unwrap_or(0);
    let shift: u64 = max_bits.saturating_sub(400);
    let bf = b.iter().map(|row| row_to_scaled_f64(row, shift)).collect();
    (bf, shift)
}

fn basis_to_scaled_f64(b: &[Vec<BigInt>]) -> Vec<Vec<f64>> {
    basis_to_scaled_f64_with_shift(b).0
}

/// Update Gram-Schmidt orthogonalization for a single row `i`, assuming
/// `b_star[0..i]` and `norm_sq[0..i]` are already up to date.
fn update_gso_row(
    i: usize,
    bf: &[Vec<f64>],
    mu: &mut [Vec<f64>],
    b_star: &mut [Vec<f64>],
    norm_sq: &mut [f64],
) {
    let d = bf[i].len();
    b_star[i].clone_from(&bf[i]);
    for j in 0..i {
        let denom = norm_sq[j];
        let dot: f64 = bf[i]
            .iter()
            .zip(&b_star[j])
            .map(|(a, c)| a * c)
            .sum();
        let mij = if denom > 1e-300 { dot / denom } else { 0.0 };
        mu[i][j] = mij;
        if mij != 0.0 {
            for l in 0..d {
                b_star[i][l] -= mij * b_star[j][l];
            }
        }
    }
    norm_sq[i] = b_star[i].iter().map(|x| x * x).sum();
}

/// Compute floating-point Gram-Schmidt orthogonalization `(mu, b_star_norm_sq, b_star)`
/// on scaled rows `bf`.
pub(crate) fn compute_gso(bf: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<f64>, Vec<Vec<f64>>) {
    let n = bf.len();
    let d = bf.first().map_or(0, Vec::len);
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut b_star = vec![vec![0.0f64; d]; n];
    let mut norm_sq = vec![0.0f64; n];

    for i in 0..n {
        update_gso_row(i, bf, &mut mu, &mut b_star, &mut norm_sq);
    }
    (mu, norm_sq, b_star)
}

fn sub_scaled_row(target: &mut [BigInt], src: &[BigInt], q: &BigInt) {
    if q.is_zero() {
        return;
    }
    for (t, s) in target.iter_mut().zip(src.iter()) {
        *t -= q * s;
    }
}

fn round_f64_to_bigint(v: f64) -> BigInt {
    if !v.is_finite() {
        return BigInt::zero();
    }
    let r = v.round();
    if r.abs() < (i128::MAX as f64) {
        BigInt::from(r as i128)
    } else {
        // High-magnitude fallback via IEEE-754 mantissa/exponent
        let bits = r.to_bits();
        let neg = (bits >> 63) != 0;
        let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
        let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
        let val = if exp >= 52 {
            BigInt::from(mant) << ((exp - 52) as usize)
        } else if exp >= 0 {
            BigInt::from(mant >> (52 - exp))
        } else {
            BigInt::zero()
        };
        if neg { -val } else { val }
    }
}

/// Clean-room LLL lattice basis reduction (default Lovász parameter `delta = 0.99`).
/// Uses scaled floating-point Gram-Schmidt with exact `BigInt` basis updates and a
/// hard swap budget (`max_swaps = 200_000`) to guarantee termination.
pub fn lll_reduce(basis: &[Vec<BigInt>], delta: f64) -> Vec<Vec<BigInt>> {
    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    if n <= 1 {
        return b;
    }
    let delta = delta.clamp(0.5, 0.999);
    let max_swaps: usize = 200_000;
    let mut swaps: usize = 0;

    let (mut bf, mut shift) = basis_to_scaled_f64_with_shift(&b);
    let d = bf.first().map_or(0, Vec::len);
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut b_star = vec![vec![0.0f64; d]; n];
    let mut norm_sq = vec![0.0f64; n];
    let mut valid_gso_upto: usize = 0;

    let mut k = 1usize;
    while k < n && swaps < max_swaps {
        while valid_gso_upto <= k {
            update_gso_row(valid_gso_upto, &bf, &mut mu, &mut b_star, &mut norm_sq);
            valid_gso_upto += 1;
        }

        // Size-reduce row k against j = k-1 ..= 0 (with online mu updates)
        let mut modified = false;
        for j in (0..k).rev() {
            if mu[k][j].abs() > 0.5 {
                let q = round_f64_to_bigint(mu[k][j]);
                if !q.is_zero() {
                    let row_j = b[j].clone();
                    sub_scaled_row(&mut b[k], &row_j, &q);
                    let qf = q.to_f64().unwrap_or(0.0);
                    mu[k][j] -= qf;
                    for l in 0..j {
                        mu[k][l] -= qf * mu[j][l];
                    }
                    modified = true;
                }
            }
        }
        if modified {
            let row_bits = b[k].iter().map(|x| x.bits()).max().unwrap_or(0);
            if row_bits > shift + 450 {
                let (new_bf, new_shift) = basis_to_scaled_f64_with_shift(&b);
                bf = new_bf;
                shift = new_shift;
                valid_gso_upto = 0;
                while valid_gso_upto <= k {
                    update_gso_row(valid_gso_upto, &bf, &mut mu, &mut b_star, &mut norm_sq);
                    valid_gso_upto += 1;
                }
            } else {
                bf[k] = row_to_scaled_f64(&b[k], shift);
                update_gso_row(k, &bf, &mut mu, &mut b_star, &mut norm_sq);
                valid_gso_upto = k + 1;
            }
        }

        // Lovász condition
        let lhs = norm_sq[k];
        let rhs = (delta - mu[k][k - 1] * mu[k][k - 1]) * norm_sq[k - 1];
        if lhs + 1e-12 >= rhs || (norm_sq[k - 1] == 0.0 && lhs == 0.0) {
            k += 1;
        } else {
            b.swap(k, k - 1);
            bf.swap(k, k - 1);
            swaps += 1;
            valid_gso_upto = k - 1;
            if k > 1 {
                k -= 1;
            }
        }
    }

    // Final exact size-reduction pass
    for i in 1..n {
        for j in (0..i).rev() {
            let denom = vec_norm_sq(&b[j]);
            if denom.is_zero() {
                continue;
            }
            let dot: BigInt = b[i].iter().zip(&b[j]).map(|(x, y)| x * y).sum();
            let twice_dot: BigInt = &dot * 2i32;
            if twice_dot.abs() > denom {
                let q = if dot.is_negative() {
                    (&twice_dot - &denom) / (&denom * 2i32)
                } else {
                    (&twice_dot + &denom) / (&denom * 2i32)
                };
                if !q.is_zero() {
                    let row_j = b[j].clone();
                    sub_scaled_row(&mut b[i], &row_j, &q);
                }
            }
        }
    }

    b
}

/// Babai's nearest-plane algorithm: given an LLL/BKZ-reduced basis and a target
/// integer vector, returns a nearby lattice vector.
pub fn babai_cvp(reduced_basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    let n = reduced_basis.len();
    let d = target.len();
    if n == 0 || d == 0 {
        return vec![BigInt::zero(); d];
    }

    let mut augmented = reduced_basis.to_vec();
    augmented.push(target.to_vec());
    let scaled = basis_to_scaled_f64(&augmented);
    let (_, norm_sq, b_star) = compute_gso(&scaled[..n]);

    let mut w_f = scaled[n].clone();
    let mut w_int = target.to_vec();

    for i in (0..n).rev() {
        let denom = norm_sq[i];
        if denom <= 1e-300 {
            continue;
        }
        let dot: f64 = w_f.iter().zip(&b_star[i]).map(|(a, c)| a * c).sum();
        let coeff = round_f64_to_bigint(dot / denom);
        if !coeff.is_zero() {
            let cf = coeff.to_f64().unwrap_or(0.0);
            for l in 0..d {
                w_int[l] -= &coeff * &reduced_basis[i][l];
                w_f[l] -= cf * scaled[i][l];
            }
        }
    }

    // Return closest lattice vector = target - residual
    target
        .iter()
        .zip(&w_int)
        .map(|(t, r)| t - r)
        .collect()
}
