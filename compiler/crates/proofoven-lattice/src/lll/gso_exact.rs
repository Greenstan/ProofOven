use super::gso::ScaledGso;
use super::reduce::lll_tick_budget;
use super::scalar::{
    bigint_div_to_scaled_f64, frexp_pos, reduce_rat_vec, vec_norm_sq, vec_to_scaled_f64,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

impl ScaledGso {
    /// High-precision fixed-point MGS fallback (`prec = 256 -> 512 -> 1024 -> 2048`)
    /// with exact rational `BigInt` fallback if cancellation exceeds `2048` bits.
    /// Skips zero entries (fast on sparse/diagonal q-ary and HNP bases) and never
    /// collapses linearly independent rows to zero.
    /// Returns `false` if the optional `max_ops` budget or wall-clock `deadline` expired.
    pub(super) fn exact_gso_row_fallback(
        &mut self,
        i: usize,
        basis: &[Vec<BigInt>],
        max_ops: &mut Option<&mut u64>,
        deadline: Option<std::time::Instant>,
        tick: &mut u64,
    ) -> bool {
        let d = self.d;
        let max_bits = basis[0..=i]
            .iter()
            .flat_map(|r| r.iter())
            .map(|x| x.bits())
            .max()
            .unwrap_or(0) as u32;
        let start_prec = if self.hp_cache_prec > 0 {
            self.hp_cache_prec
        } else if max_bits > 180 {
            384
        } else {
            256
        };
        for prec in [256u32, 384, 512, 1024, 2048] {
            if prec < start_prec {
                continue;
            }
            if !lll_tick_budget(max_ops, deadline, tick, 1) {
                return false;
            }
            let shift = prec;
            let reuse = if self.hp_cache_prec == prec {
                self.hp_cache_valid.min(i)
            } else {
                0
            };
            let mut bs_vec = if self.hp_cache_prec == prec {
                let mut v = std::mem::take(&mut self.hp_cache_vec);
                v.truncate(reuse);
                v.reserve(i + 1 - reuse);
                v
            } else {
                Vec::with_capacity(i + 1)
            };
            let mut bs_nsq = if self.hp_cache_prec == prec {
                let mut v = std::mem::take(&mut self.hp_cache_nsq);
                v.truncate(reuse);
                v.reserve(i + 1 - reuse);
                v
            } else {
                Vec::with_capacity(i + 1)
            };
            let mut mu_row: Vec<(f64, i64)> = vec![(0.0, 0); i];
            let mut resolved = true;
            let mut is_dep = false;
            let denom_shift = BigInt::one() << shift;

            for r in reuse..=i {
                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                    return false;
                }
                let row_max_bits = basis[r].iter().map(|x| x.bits()).max().unwrap_or(0);
                let orig_bits = 2 * (row_max_bits + (shift as u64));
                let mut w: Vec<BigInt> = basis[r]
                    .iter()
                    .map(|x| if x.is_zero() { BigInt::zero() } else { x << shift })
                    .collect();
                let mut proj_acc = vec![BigInt::zero(); r];

                // Modified Gram-Schmidt in fixed-point BigInt (sparse-aware, early-exit).
                // For well-conditioned prefix rows r < i, one pass suffices; run a second
                // pass on row i (or any row with > 64 bits of cancellation) for full accuracy.
                let mut wn_sq = BigInt::zero();
                let max_passes = if r == i { 2 } else { 1 };
                for pass in 0..max_passes {
                    let mut any_proj = false;
                    for j in 0..r {
                        if !lll_tick_budget(max_ops, deadline, tick, 1) {
                            return false;
                        }
                        if bs_nsq[j].is_zero() {
                            continue;
                        }
                        let mut dot = BigInt::zero();
                        for (a, b) in w.iter().zip(&bs_vec[j]) {
                            if !a.is_zero() && !b.is_zero() {
                                dot += a * b;
                            }
                        }
                        if dot.is_zero() {
                            continue;
                        }
                        let mij = (dot << shift) / &bs_nsq[j];
                        if mij.is_zero() {
                            continue;
                        }
                        any_proj = true;
                        if r == i {
                            proj_acc[j] += &mij;
                        }
                        for l in 0..d {
                            if !bs_vec[j][l].is_zero() {
                                let sub = (&mij * &bs_vec[j][l]) >> shift;
                                w[l] -= sub;
                            }
                        }
                    }
                    if pass == 0 && r < i {
                        wn_sq = vec_norm_sq(&w);
                        if !wn_sq.is_zero() && wn_sq.bits() + 128 >= orig_bits {
                            break;
                        }
                        // Strong cancellation on prefix row: run reorthogonalization pass
                        if any_proj {
                            for j in 0..r {
                                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                                    return false;
                                }
                                if bs_nsq[j].is_zero() {
                                    continue;
                                }
                                let mut dot = BigInt::zero();
                                for (a, b) in w.iter().zip(&bs_vec[j]) {
                                    if !a.is_zero() && !b.is_zero() {
                                        dot += a * b;
                                    }
                                }
                                if dot.is_zero() {
                                    continue;
                                }
                                let mij = (dot << shift) / &bs_nsq[j];
                                if mij.is_zero() {
                                    continue;
                                }
                                for l in 0..d {
                                    if !bs_vec[j][l].is_zero() {
                                        let sub = (&mij * &bs_vec[j][l]) >> shift;
                                        w[l] -= sub;
                                    }
                                }
                            }
                        }
                        wn_sq = vec_norm_sq(&w);
                        break;
                    }
                    if !any_proj {
                        break;
                    }
                }
                if r == i {
                    wn_sq = vec_norm_sq(&w);
                }
                let wn_bits = wn_sq.bits();
                // Require at least 110 bits of surviving relative precision above the rounding floor.
                let min_trust_bits = orig_bits.saturating_sub(2 * (shift.saturating_sub(64)) as u64);
                if wn_sq.is_zero() || wn_bits <= min_trust_bits.max(16) {
                    if r == i && prec >= 2048.max(max_bits + 256) {
                        is_dep = true;
                    } else {
                        self.hp_cache_valid = 0;
                        resolved = false;
                        break;
                    }
                }
                if r == i {
                    for j in 0..i {
                        if !bs_nsq[j].is_zero() && !proj_acc[j].is_zero() {
                            let (mm, me) = bigint_div_to_scaled_f64(&proj_acc[j], &denom_shift);
                            mu_row[j] = (mm, me);
                        }
                    }
                    if !is_dep && !wn_sq.is_zero() {
                        let (w_scaled, w_exp) = vec_to_scaled_f64(&w);
                        let wn = w_scaled.iter().map(|x| x * x).sum::<f64>().sqrt();
                        if wn > 0.0 && wn.is_finite() {
                            let (m, qe) = frexp_pos(wn);
                            self.is_zero[i] = false;
                            let inv_wn = 1.0 / wn;
                            for l in 0..d {
                                self.unit_b_star[i][l] = w_scaled[l] * inv_wn;
                            }
                            self.norm_mant[i] = m;
                            self.norm_exp[i] = w_exp - (shift as i64) + qe;
                            for j in 0..i {
                                self.mu_mant[i][j] = mu_row[j].0;
                                self.mu_exp[i][j] = mu_row[j].1;
                            }
                            bs_vec.push(w);
                            bs_nsq.push(wn_sq);
                            self.hp_cache_prec = prec;
                            self.hp_cache_valid = i + 1;
                            self.hp_cache_vec = bs_vec;
                            self.hp_cache_nsq = bs_nsq;
                            return true;
                        }
                        resolved = false;
                        break;
                    }
                    if !resolved {
                        break;
                    }
                }
                bs_vec.push(w);
                bs_nsq.push(wn_sq);
            }
            if resolved && is_dep {
                break;
            }
        }

        // Exact rational BigInt Gram-Schmidt fallback for extreme cancellation or true dependence.
        let mut bs_num: Vec<Vec<BigInt>> = Vec::with_capacity(i + 1);
        let mut bs_den: Vec<BigInt> = Vec::with_capacity(i + 1);
        let mut bs_norm_sq: Vec<BigInt> = Vec::with_capacity(i + 1);

        for r in 0..=i {
            if !lll_tick_budget(max_ops, deadline, tick, 1) {
                return false;
            }
            let row_r = &basis[r];
            let mut cur_num = row_r.clone();
            let mut cur_den = BigInt::one();

            for j in 0..r {
                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                    return false;
                }
                if bs_norm_sq[j].is_zero() {
                    if r == i {
                        self.mu_mant[i][j] = 0.0;
                        self.mu_exp[i][j] = 0;
                    }
                    continue;
                }
                let dot_num: BigInt = row_r
                    .iter()
                    .zip(&bs_num[j])
                    .map(|(a, b)| a * b)
                    .sum();
                if dot_num.is_zero() {
                    if r == i {
                        self.mu_mant[i][j] = 0.0;
                        self.mu_exp[i][j] = 0;
                    }
                    continue;
                }
                let mut mu_num = &dot_num * &bs_den[j];
                let mut mu_den = bs_norm_sq[j].clone();
                let g_mu = mu_num.abs().gcd(&mu_den);
                if g_mu > BigInt::one() {
                    mu_num /= &g_mu;
                    mu_den /= &g_mu;
                }
                if r == i {
                    let (mm, me) = bigint_div_to_scaled_f64(&mu_num, &mu_den);
                    self.mu_mant[i][j] = mm;
                    self.mu_exp[i][j] = me;
                }
                let g_cross = mu_num.abs().gcd(&bs_den[j]);
                let a = if g_cross > BigInt::one() {
                    &mu_num / &g_cross
                } else {
                    mu_num
                };
                let b_den = if g_cross > BigInt::one() {
                    &bs_den[j] / &g_cross
                } else {
                    bs_den[j].clone()
                };
                let proj_den = mu_den * b_den;
                let g_d = cur_den.gcd(&proj_den);
                let mul_cur = &proj_den / &g_d;
                let mul_proj = &cur_den / &g_d;
                let coeff_proj = a * mul_proj;
                for l in 0..d {
                    cur_num[l] = &cur_num[l] * &mul_cur - &coeff_proj * &bs_num[j][l];
                }
                cur_den *= mul_cur;
                reduce_rat_vec(&mut cur_num, &mut cur_den);
            }

            let nsq = vec_norm_sq(&cur_num);
            bs_num.push(cur_num);
            bs_den.push(cur_den);
            bs_norm_sq.push(nsq);
        }

        let num_i = &bs_num[i];
        let den_i = &bs_den[i];
        if bs_norm_sq[i].is_zero() {
            self.is_zero[i] = true;
            self.norm_mant[i] = 0.0;
            self.norm_exp[i] = 0;
            self.unit_b_star[i].fill(0.0);
        } else {
            let (w_scaled, w_exp) = vec_to_scaled_f64(num_i);
            let wn = w_scaled.iter().map(|x| x * x).sum::<f64>().sqrt();
            if wn == 0.0 || !wn.is_finite() {
                self.is_zero[i] = true;
                self.norm_mant[i] = 0.0;
                self.norm_exp[i] = 0;
                self.unit_b_star[i].fill(0.0);
                return true;
            }
            let (dm, de) = vec_to_scaled_f64(std::slice::from_ref(den_i));
            let raw_norm = wn / dm[0];
            let (m, qe) = frexp_pos(raw_norm);
            self.is_zero[i] = false;
            let inv_wn = 1.0 / wn;
            for l in 0..d {
                self.unit_b_star[i][l] = w_scaled[l] * inv_wn;
            }
            self.norm_mant[i] = m;
            self.norm_exp[i] = w_exp - de + qe;
        }
        true
    }
}
