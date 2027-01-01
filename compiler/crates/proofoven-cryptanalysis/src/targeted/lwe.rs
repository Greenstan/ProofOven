//! Small-LWE lattice attack (Gaussian elimination, q-ary CVP, and Kannan embedding).

use super::math_util::{mod_inv, mod_norm, verify_lwe_candidate};
use super::types_report::{AttackBudget, AuditPolicy, CheckResult, TargetAuditReport};
use super::types_targets::SmallLweTarget;
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_lattice::{babai_cvp, bkz_reduce, lll_reduce, q_ary_image};

/// Exact Gaussian elimination solver for `A * s == b (mod q)` over Z_q.
/// Returns `Some(s)` when a unique solution exists using invertible pivots mod q.
fn solve_linear_mod_q(a: &[Vec<BigInt>], b: &[BigInt], q: &BigInt) -> Option<Vec<BigInt>> {
    let m = a.len();
    let n = a.first()?.len();
    if m < n || b.len() != m || *q <= BigInt::one() {
        return None;
    }
    let mut mat: Vec<Vec<BigInt>> = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r: Vec<BigInt> = row.iter().map(|x| mod_norm(x, q)).collect();
            r.push(mod_norm(&b[i], q));
            r
        })
        .collect();
    let mut pivot_row = 0usize;
    let mut pivot_cols = Vec::with_capacity(n);
    for col in 0..n {
        let found = (pivot_row..m).find(|&r| mod_inv(&mat[r][col], q).is_some());
        let Some(r) = found else {
            return None;
        };
        mat.swap(pivot_row, r);
        let inv = mod_inv(&mat[pivot_row][col], q)?;
        for entry in &mut mat[pivot_row][col..=n] {
            *entry = mod_norm(&(&*entry * &inv), q);
        }
        for row in 0..m {
            if row == pivot_row || mat[row][col].is_zero() {
                continue;
            }
            let factor = mat[row][col].clone();
            for c in col..=n {
                let sub = &factor * &mat[pivot_row][c];
                mat[row][c] = mod_norm(&(&mat[row][c] - sub), q);
            }
        }
        pivot_cols.push((pivot_row, col));
        pivot_row += 1;
    }
    let mut s = vec![BigInt::zero(); n];
    for (r, c) in pivot_cols {
        s[c] = mod_norm(&mat[r][n], q);
    }
    Some(s)
}

pub(super) fn audit_lwe(
    t: &SmallLweTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let unmodeled = vec![
        "Large LWE instances (dimension > budget or large BKZ/sieving blocks)".to_string(),
        "Dual/primal scaling variants and modulus-switching attacks".to_string(),
    ];

    let m = t.a.len();
    let n = t.a.first().map_or(0, Vec::len);
    let dim = m + n;
    bounds.push(format!("LWE A is {m}x{n}, q = {} bits", t.q.bits()));
    if m == 0
        || n == 0
        || t.b.len() != m
        || t.a.iter().any(|r| r.len() != n)
        || t.q <= BigInt::one()
        || t.secret_bound.as_ref().is_some_and(|b| b < &BigInt::zero())
    {
        let msg = "malformed LWE dimensions, q <= 1, or negative secret_bound".to_string();
        checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_LWE_INVALID",
            &msg,
            &["Supply a rectangular m x n matrix A, length-m vector b, and modulus q > 1".to_string()],
        ));
    } else if dim + 1 > budget.max_lattice_dim.min(policy.max_lwe_dim) {
        checks.push(CheckResult::skipped(
            "Small-LWE lattice",
            format!("lattice dimension {dim} exceeds budget {}", budget.max_lattice_dim.min(policy.max_lwe_dim)),
        ));
    } else {
        let error_bound = t
            .error_bound
            .clone()
            .unwrap_or_else(|| (t.q.clone() >> 4usize).max(BigInt::one()));
        bounds.push(format!("error_bound = {}", error_bound));
        if error_bound < BigInt::zero() {
            let msg = "LWE error_bound is negative".to_string();
            checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_LWE_INVALID",
                &msg,
                &["Specify a non-negative error_bound".to_string()],
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "small_lwe".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        if &error_bound * BigInt::from(2u32) + BigInt::one() >= t.q {
            let msg = format!(
                "LWE error_bound ({}) covers the entire modulus q ({}): 2*error_bound + 1 >= q, so every secret trivially satisfies the bound (vacuous target)",
                error_bound, t.q
            );
            checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_LWE_INVALID",
                &msg,
                &["Specify an error_bound strictly smaller than floor((q - 1) / 2)".to_string()],
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "small_lwe".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        let mut found_s: Option<Vec<BigInt>> = None;

        // 0) Exact linear solve over Z_q when error_bound == 0 (handles arbitrary uniform s).
        if error_bound.is_zero() {
            searched.push("Small-LWE exact linear solve mod q (noiseless e=0)".to_string());
            if let Some(s_cand) = solve_linear_mod_q(&t.a, &t.b, &t.q)
                && verify_lwe_candidate(t, &s_cand, &error_bound)
            {
                found_s = Some(s_cand);
            }
        }
        // Trivial zero-secret check.
        if found_s.is_none() {
            let zero_s = vec![BigInt::zero(); n];
            if verify_lwe_candidate(t, &zero_s, &error_bound) {
                found_s = Some(zero_s);
            }
        }

        let block = t.block_size.unwrap_or(10).clamp(2, 20);
        if found_s.is_none() {
            if let Some(req) = t.block_size
                && req != block
            {
                bounds.push(format!(
                    "requested block_size={req}; engine uses clamped block={block}"
                ));
            }
            let reduction_cost = (dim as u64)
                .saturating_pow(3)
                .saturating_mul(2)
                .saturating_add(
                    (dim as u64)
                        .saturating_mul(block as u64)
                        .saturating_mul(8),
                )
                .max(1);
            if !budget.charge(reduction_cost) {
                bounds.push(format!(
                    "Small-LWE lattice reduction (dim={dim}, block={block}) skipped: budget exhausted"
                ));
                checks.push(CheckResult::skipped(
                    "Small-LWE lattice",
                    "attack budget exhausted before lattice reduction",
                ));
                return TargetAuditReport {
                    target_name,
                    target_kind: "small_lwe".to_string(),
                    checks,
                    witnesses,
                    diagnostics,
                    horizon: horizon_for(searched, bounds, unmodeled, false),
                };
            }
            let b_norm: Vec<BigInt> = t.b.iter().map(|bi| mod_norm(bi, &t.q)).collect();

            // 1) For general uniform-secret LWE (secret_bound is None), solve BDD on the
            //    m-dim q-ary image lattice Lambda_q(A) with zero secret-coordinate penalty,
            //    then invert A*s == v (mod q) for s.
            if t.secret_bound.is_none()
                && let Ok(img_basis) = q_ary_image(&t.a, &t.q)
            {
                searched.push(format!(
                    "Small-LWE q-ary image Lambda_q(A) BDD + linear solve (dim={m})"
                ));
                let mut img_red = lll_reduce(&img_basis, 0.99);
                if block > 2 {
                    img_red = bkz_reduce(&img_red, block, 4);
                }
                let v = babai_cvp(&img_red, &b_norm);
                if let Some(s_cand) = solve_linear_mod_q(&t.a, &v, &t.q)
                    && verify_lwe_candidate(t, &s_cand, &error_bound)
                {
                    found_s = Some(s_cand);
                }
                // Kannan embedding on Lambda_q(A): dim m+1, row [-b | M] finds short (e, M).
                if found_s.is_none() {
                    let m_embed = {
                        let bound_bits = error_bound.bits().max(1);
                        (BigInt::one() << (bound_bits + 3)) * BigInt::from(m as u64 + 1)
                    };
                    let emb_dim = m + 1;
                    let mut emb: Vec<Vec<BigInt>> = Vec::with_capacity(emb_dim);
                    for row in &img_basis {
                        let mut r = vec![BigInt::zero(); emb_dim];
                        r[..m].clone_from_slice(row);
                        emb.push(r);
                    }
                    let mut trow = vec![BigInt::zero(); emb_dim];
                    for i in 0..m {
                        trow[i] = mod_norm(&(-&b_norm[i]), &t.q);
                    }
                    trow[m] = m_embed.clone();
                    emb.push(trow);
                    let mut red = lll_reduce(&emb, 0.99);
                    if block > 2 {
                        red = bkz_reduce(&red, block, 4);
                    }
                    for row in &red {
                        let last = &row[m];
                        if last == &m_embed || last == &(-&m_embed) {
                            let sign = if last == &m_embed {
                                BigInt::one()
                            } else {
                                -BigInt::one()
                            };
                            // v_i = b_i + e_i_signed (since A*s - b = -e).
                            let v_cand: Vec<BigInt> = (0..m)
                                .map(|i| mod_norm(&(&b_norm[i] + &row[i] * &sign), &t.q))
                                .collect();
                            if let Some(s_cand) = solve_linear_mod_q(&t.a, &v_cand, &t.q)
                                && verify_lwe_candidate(t, &s_cand, &error_bound)
                            {
                                found_s = Some(s_cand);
                                break;
                            }
                        }
                    }
                }
            }

            // 2) Primal Bai-Galbraith embedding [A^T | I_n] (for small-secret LWE or fallback).
            if found_s.is_none() {
                searched.push(format!(
                    "Small-LWE primal q-ary lattice (LLL/BKZ + Babai CVP/embedding, dim={dim})"
                ));
                let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(dim);
                for j in 0..n {
                    let mut row = vec![BigInt::zero(); dim];
                    for i in 0..m {
                        row[i] = mod_norm(&t.a[i][j], &t.q);
                    }
                    row[m + j] = BigInt::one();
                    basis.push(row);
                }
                for i in 0..m {
                    let mut row = vec![BigInt::zero(); dim];
                    row[i] = t.q.clone();
                    basis.push(row);
                }
                let mut reduced = lll_reduce(&basis, 0.99);
                if block > 2 {
                    reduced = bkz_reduce(&reduced, block, 4);
                }

                // Babai CVP: target (b, 0)
                let mut target_vec = vec![BigInt::zero(); dim];
                for i in 0..m {
                    target_vec[i] = b_norm[i].clone();
                }
                let closest = babai_cvp(&reduced, &target_vec);
                let s_cand: Vec<BigInt> = closest[m..m + n]
                    .iter()
                    .map(|x| mod_norm(x, &t.q))
                    .map(|x| if x > (&t.q >> 1usize) { x - &t.q } else { x })
                    .collect();
                if verify_lwe_candidate(t, &s_cand, &error_bound) {
                    found_s = Some(s_cand);
                }

                // Kannan embedding fallback: add row [-b^T | 0 | M] in dimension dim+1.
                if found_s.is_none() {
                    let m_embed = {
                        let bound_bits = error_bound.bits().max(1);
                        (BigInt::one() << (bound_bits + 3)) * BigInt::from((m + n) as u64 + 1)
                    };
                    let emb_dim = dim + 1;
                    let mut emb_basis: Vec<Vec<BigInt>> = Vec::with_capacity(emb_dim);
                    for row in &basis {
                        let mut r = vec![BigInt::zero(); emb_dim];
                        r[..dim].clone_from_slice(row);
                        emb_basis.push(r);
                    }
                    let mut trow = vec![BigInt::zero(); emb_dim];
                    for i in 0..m {
                        trow[i] = mod_norm(&(-&t.b[i]), &t.q);
                    }
                    trow[dim] = m_embed.clone();
                    emb_basis.push(trow);
                    let mut red = lll_reduce(&emb_basis, 0.99);
                    if block > 2 {
                        red = bkz_reduce(&red, block, 4);
                    }
                    for row in &red {
                        let last = &row[dim];
                        if last == &m_embed || last == &(-&m_embed) {
                            let sign = if last == &m_embed {
                                BigInt::one()
                            } else {
                                -BigInt::one()
                            };
                            let cand: Vec<BigInt> = row[m..m + n]
                                .iter()
                                .map(|x| {
                                    let v = mod_norm(&(x * &sign), &t.q);
                                    if v > (&t.q >> 1usize) { v - &t.q } else { v }
                                })
                                .collect();
                            if verify_lwe_candidate(t, &cand, &error_bound) {
                                found_s = Some(cand);
                                break;
                            }
                        }
                    }
                }
            }
        }

        if let Some(s) = found_s {
            let secret_str = s
                .iter()
                .map(|x| format!("0x{:x}", x))
                .collect::<Vec<_>>()
                .join(",");
            let summary = format!("Small-LWE secret recovered for target `{target_name}` via lattice reduction");
            let w = build_witness(
                "BRK-LWE-LATTICE",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("s=[{secret_str}]"),
                vec![
                    format!("solved LWE instance (linear mod q / q-ary image BDD / primal lattice, dim={dim})"),
                    "independently verified ||(A*s - b) mod q||_inf <= error_bound".to_string(),
                ],
                vec![
                    "Increase LWE dimension/modulus to meet your security target and keep error distribution wide enough".to_string(),
                ],
            );
            checks.push(CheckResult::broken("Small-LWE lattice", "BRK-LWE-LATTICE", &summary));
            witnesses.push(w);
        } else {
            checks.push(CheckResult::passed(
                "Small-LWE lattice",
                "no secret vector found within LLL/BKZ + babai/embedding budget",
            ));
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "small_lwe".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

