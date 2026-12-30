use crate::bkz::bkz_reduce;
use crate::constructions::hnp_lattice;
use crate::lll::lll_reduce;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed};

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
/// Does not pre-veto `d == 0`: the caller's `verify_candidate` callback (when
/// provided) and the actual sample equations determine validity.
fn verify_hnp_candidate(
    d: &BigInt,
    n: &BigInt,
    samples: &[HnpSample],
    verify_candidate: Option<&dyn Fn(&BigInt) -> bool>,
) -> bool {
    let d_norm = mod_norm(d, n);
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

/// Same as [`solve_hnp_lattice`], with an optional BKZ block size (`>= 2`;
/// values larger than the lattice dimension run full-lattice block size).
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
    let mut lattice_samples: Vec<(BigInt, BigInt, u32)> = Vec::with_capacity(m);

    for s in samples {
        if s.known_msb_bits == 0 || s.known_msb_bits >= n_bits {
            return None;
        }
        let l_u32 = u32::try_from(s.known_msb_bits).ok()?;
        let s_inv = mod_inv(&s.s, n)?;
        let shift = n_bits - s.known_msb_bits;
        let k_offset = &s.known_msb_val << shift;
        // k_i - k_offset = (s_i^-1 * r_i) * d + (s_i^-1 * h_i - k_offset) (mod n)
        let ti = mod_norm(&(&s_inv * &s.r), n);
        let ui = mod_norm(&(&s_inv * &s.h - k_offset), n);
        lattice_samples.push((ti, ui, l_u32));
    }

    // Use exact per-sample scaling `2^(l_i + 1)` and per-sample centering `2^(n_bits - l_i - 1)`.
    let basis = hnp_lattice(n, &lattice_samples).ok()?;
    let dim = m + 2;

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
        let block = bkz_block_size.unwrap_or(10);
        if block >= 2 {
            let eff_block = block.min(dim);
            let bkz_basis = bkz_reduce(&lll_basis, eff_block, 4);
            if let Some(d) = check_rows(&bkz_basis) {
                return Some(d);
            }
        }
    }

    None
}
