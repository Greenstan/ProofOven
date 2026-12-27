use crate::lll::{compute_gso, lll_reduce};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};

/// Bounded Schnorr-Euchner enumeration over a projected block `[j..=k]`.
/// Returns integer coefficients `coeffs` (length `block_len`) of a shorter
/// non-zero projected vector if one exists with strictly smaller norm than `b_star[j]`.
fn enumerate_block(
    mu: &[Vec<f64>],
    norm_sq: &[f64],
    j: usize,
    k: usize,
    max_nodes: usize,
) -> Option<Vec<i64>> {
    let m = k - j + 1;
    if m <= 1 || norm_sq[j] <= 1e-300 {
        return None;
    }

    let mut best_norm = norm_sq[j] * 0.999_999;
    let mut best_coeffs: Option<Vec<i64>> = None;
    let mut nodes: usize = 0;

    let mut coeffs = vec![0i64; m];
    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: isize,
        m: usize,
        j: usize,
        mu: &[Vec<f64>],
        norm_sq: &[f64],
        partial_norm: f64,
        coeffs: &mut [i64],
        best_norm: &mut f64,
        best_coeffs: &mut Option<Vec<i64>>,
        nodes: &mut usize,
        max_nodes: usize,
    ) {
        if *nodes >= max_nodes {
            return;
        }
        *nodes += 1;

        if level < 0 {
            if partial_norm < *best_norm && coeffs.iter().any(|&c| c != 0) {
                *best_norm = partial_norm;
                *best_coeffs = Some(coeffs.to_vec());
            }
            return;
        }

        let idx = level as usize;
        let row = j + idx;
        let bnorm = norm_sq[row];
        if bnorm <= 1e-300 {
            return;
        }
        let mut center = 0.0f64;
        for t in (idx + 1)..m {
            center -= (coeffs[t] as f64) * mu[j + t][row];
        }
        let remain = *best_norm - partial_norm;
        if remain <= 0.0 {
            return;
        }
        let radius = (remain / bnorm).sqrt();
        let lo = (center - radius).ceil() as i64;
        let hi = (center + radius).floor() as i64;
        let c0 = center.round() as i64;

        // Visit integers in Schnorr-Euchner zig-zag order around c0
        let span = (hi - lo).clamp(0, 64);
        for step in 0..=span {
            let cand = if step == 0 {
                c0
            } else {
                let d = (step + 1) / 2;
                if step % 2 == 1 { c0 + d } else { c0 - d }
            };
            if cand < lo || cand > hi {
                continue;
            }
            let diff = (cand as f64) - center;
            let new_norm = partial_norm + diff * diff * bnorm;
            if new_norm < *best_norm {
                coeffs[idx] = cand;
                dfs(
                    level - 1,
                    m,
                    j,
                    mu,
                    norm_sq,
                    new_norm,
                    coeffs,
                    best_norm,
                    best_coeffs,
                    nodes,
                    max_nodes,
                );
            }
        }
        coeffs[idx] = 0;
    }

    dfs(
        (m as isize) - 1,
        m,
        j,
        mu,
        norm_sq,
        0.0,
        &mut coeffs,
        &mut best_norm,
        &mut best_coeffs,
        &mut nodes,
        max_nodes,
    );
    best_coeffs
}

/// Clean-room BKZ-`block_size` lattice reduction (block sizes `<= 20`) with
/// bounded enumeration and LLL re-reduction after each insertion.
pub fn bkz_reduce(basis: &[Vec<BigInt>], block_size: usize, max_tours: usize) -> Vec<Vec<BigInt>> {
    let mut b = lll_reduce(basis, 0.99);
    let n = b.len();
    let beta = block_size.clamp(2, 20);
    if n <= 2 || beta <= 2 {
        return b;
    }
    let d = b[0].len();
    let tours = max_tours.clamp(1, 32);

    for _ in 0..tours {
        let mut improved = false;
        for j in 0..(n - 1) {
            let k = (j + beta - 1).min(n - 1);
            let max_bits = b
                .iter()
                .flat_map(|r| r.iter())
                .map(|x| x.bits())
                .max()
                .unwrap_or(0);
            let shift: u64 = max_bits.saturating_sub(400);
            let bf: Vec<Vec<f64>> = b
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|x| {
                            if shift == 0 {
                                x.to_f64().unwrap_or(0.0)
                            } else {
                                (x >> shift).to_f64().unwrap_or(0.0)
                            }
                        })
                        .collect()
                })
                .collect();
            let (mu, norm_sq, _) = compute_gso(&bf);

            if let Some(coeffs) = enumerate_block(&mu, &norm_sq, j, k, 25_000) {
                // Build combined vector v = sum coeffs[t] * b[j + t]
                let mut v = vec![BigInt::zero(); d];
                for (t, &c) in coeffs.iter().enumerate() {
                    if c != 0 {
                        let cb = BigInt::from(c);
                        for l in 0..d {
                            v[l] += &cb * &b[j + t][l];
                        }
                    }
                }
                if v.iter().any(|x| !x.is_zero()) {
                    // Insert v before position j, reduce with LLL, drop zero row
                    b.insert(j, v);
                    b = lll_reduce(&b, 0.99);
                    b.retain(|row| row.iter().any(|x| !x.is_zero()));
                    while b.len() > n {
                        b.pop();
                    }
                    improved = true;
                }
            }
        }
        if !improved {
            break;
        }
    }

    b
}
