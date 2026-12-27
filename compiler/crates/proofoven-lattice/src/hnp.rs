use crate::bkz::bkz_reduce;
use crate::lll::lll_reduce;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// One signature/equation sample for the Hidden Number Problem (HNP):
/// `s_i * k_i = h_i + r_i * d (mod n)`, where the top `known_msb_bits` of `k_i`
/// equal `known_msb_val` (e.g., `known_msb_val = 0` for leading-zero nonce bias).
#[derive(Debug, Clone)]
pub struct HnpSample {
    pub r: BigInt,
    pub s: BigInt,
    pub h: BigInt,
    pub known_msb_bits: usize,
    pub known_msb_val: BigInt,
}

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, n).extended_gcd(n);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, n))
    } else {
        None
    }
}

/// Verify whether a candidate scalar `d` reproduces nonces `k_i` matching the
/// known MSB constraints across every sample (and optional external checker).
fn verify_hnp_candidate(
    d: &BigInt,
    n: &BigInt,
    samples: &[HnpSample],
    verify_candidate: Option<&dyn Fn(&BigInt) -> bool>,
) -> bool {
    let d_norm = mod_norm(d, n);
    if d_norm.is_zero() {
        return false;
    }
    let n_bits = n.bits() as usize;
    for s in samples {
        let Some(s_inv) = mod_inv(&s.s, n) else {
            return false;
        };
        let k = mod_norm(&(&s_inv * (&s.h + &s.r * &d_norm)), n);
        if s.known_msb_bits == 0 || s.known_msb_bits >= n_bits {
            return false;
        }
        let shift = n_bits - s.known_msb_bits;
        let msb = &k >> shift;
        if msb != s.known_msb_val {
            return false;
        }
    }
    if let Some(check) = verify_candidate {
        check(&d_norm)
    } else {
        true
    }
}

/// Build the Kannan-embedded `(m + 2)`-dimensional HNP lattice and solve for the
/// secret scalar `d` via LLL (with BKZ fallback), concretely verifying every candidate.
pub fn solve_hnp_lattice(
    n: &BigInt,
    samples: &[HnpSample],
    verify_candidate: Option<&dyn Fn(&BigInt) -> bool>,
) -> Option<BigInt> {
    solve_hnp_lattice_with_block(n, samples, verify_candidate, None)
}

/// Same as [`solve_hnp_lattice`], with an optional BKZ block size (clamped to
/// the pure-Rust BKZ engine's supported range `2..=20`).
pub fn solve_hnp_lattice_with_block(
    n: &BigInt,
    samples: &[HnpSample],
    verify_candidate: Option<&dyn Fn(&BigInt) -> bool>,
    bkz_block_size: Option<usize>,
) -> Option<BigInt> {
    let m = samples.len();
    if m < 2 || n <= &BigInt::one() {
        return None;
    }
    let n_bits = n.bits() as usize;
    let mut t_vals = Vec::with_capacity(m);
    let mut u_vals = Vec::with_capacity(m);
    let mut min_msb = usize::MAX;

    for s in samples {
        if s.known_msb_bits == 0 || s.known_msb_bits >= n_bits {
            return None;
        }
        min_msb = min_msb.min(s.known_msb_bits);
        let s_inv = mod_inv(&s.s, n)?;
        let shift = n_bits - s.known_msb_bits;
        let k_offset = &s.known_msb_val << shift;
        // k_i - k_offset = (s_i^-1 * r_i) * d + (s_i^-1 * h_i - k_offset) (mod n)
        let ti = mod_norm(&(&s_inv * &s.r), n);
        let ui = mod_norm(&(&s_inv * &s.h - k_offset), n);
        t_vals.push(ti);
        u_vals.push(ui);
    }

    // Bound B = 2^(n_bits - min_msb)
    let ell = n_bits - min_msb;
    let bound_b = BigInt::one() << ell;
    // Scale by 2^min_msb so all entries stay exact integers:
    // Row i (0..m):   [0, ..., n * 2^min_msb, ..., 0, 0, 0]
    // Row m:          [t_0 * 2^min_msb, ..., t_{m-1} * 2^min_msb, 1, 0]
    // Row m+1:        [u_0 * 2^min_msb, ..., u_{m-1} * 2^min_msb, 0, n]
    // Wait: with center shift B/2: k'_i - B/2 in [-B/2, B/2], scale factor = 2^(min_msb + 1).
    let scale = BigInt::one() << (min_msb + 1);
    let half_b = &bound_b >> 1;
    let dim = m + 2;
    let mut basis = vec![vec![BigInt::zero(); dim]; dim];

    for i in 0..m {
        basis[i][i] = n * &scale;
    }
    for i in 0..m {
        basis[m][i] = &t_vals[i] * &scale;
        basis[m + 1][i] = mod_norm(&(&u_vals[i] - &half_b), n) * &scale;
    }
    // Weight on d column: B / n -> multiplied by `scale` = 2 * B * 2^min_msb / n ≈ 2
    basis[m][m] = BigInt::from(2);
    // Weight on Kannan embedding column: B * scale ≈ 2 * n
    basis[m + 1][m + 1] = n * BigInt::from(2);

    let check_rows = |reduced: &[Vec<BigInt>]| -> Option<BigInt> {
        let target_embed = n * BigInt::from(2);
        for row in reduced {
            let emb = &row[m + 1];
            if emb == &target_embed || emb == &-&target_embed {
                let sign = if emb == &target_embed {
                    BigInt::one()
                } else {
                    -BigInt::one()
                };
                // row[m] = +/- 2 * d
                let d_raw = (&row[m] * &sign) / BigInt::from(2);
                for cand in [mod_norm(&d_raw, n), mod_norm(&-&d_raw, n)] {
                    if verify_hnp_candidate(&cand, n, samples, verify_candidate) {
                        return Some(cand);
                    }
                }
            }
        }
        None
    };

    let lll_basis = lll_reduce(&basis, 0.99);
    if let Some(d) = check_rows(&lll_basis) {
        return Some(d);
    }

    if dim <= 45 {
        let block = bkz_block_size.unwrap_or(10).clamp(2, 20);
        let bkz_basis = bkz_reduce(&lll_basis, block, 4);
        if let Some(d) = check_rows(&bkz_basis) {
            return Some(d);
        }
    }

    None
}
