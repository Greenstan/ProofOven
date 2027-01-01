//! RSA Hastad broadcast and linearly-padded broadcast recovery checks.

use super::math_util::{mod_inv, mod_norm};
use super::rsa_validate_multi::rsa_repair;
use super::types_report::{AttackBudget, CheckResult, TargetAuditReport};
use super::types_targets::{RsaBroadcastTarget, RsaCongruence};
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_lattice::{coppersmith_small_root_with_budget, hastad_crt_root_check};

fn hastad_pair_plaintext_ok(m: &BigInt, e: u32, pair: &RsaCongruence) -> bool {
    let a = pair.a.clone().unwrap_or_else(BigInt::one);
    let b = pair.b.clone().unwrap_or_else(BigInt::zero);
    let x = mod_norm(&(&a * m + &b), &pair.n);
    x.modpow(&BigInt::from(e), &pair.n) == mod_norm(&pair.c, &pair.n)
}

/// Linear-padded Håstad broadcast via monic CRT polynomial + univariate Coppersmith.
/// Each congruence is `(a_i*m + b_i)^e == c_i (mod n_i)` with pairwise-coprime `n_i`.
fn hastad_linear_padded_root(
    e: u32,
    pairs: &[RsaCongruence],
    budget: &mut AttackBudget,
    bounds: &mut Vec<String>,
) -> Option<BigInt> {
    if e < 2 || e > 9 || pairs.len() < e as usize {
        return None;
    }
    let degree = e as usize;
    let mut polys: Vec<Vec<BigInt>> = Vec::with_capacity(pairs.len());
    for p in pairs {
        if p.n <= BigInt::one() {
            return None;
        }
        let n = &p.n;
        let a = mod_norm(&p.a.clone().unwrap_or_else(BigInt::one), n);
        let b = mod_norm(&p.b.clone().unwrap_or_else(BigInt::zero), n);
        if a.is_zero() {
            return None;
        }
        // (a*x + b)^e - c
        let mut coeffs = vec![BigInt::zero(); degree + 1];
        let mut binom = BigInt::one();
        let mut a_pow = BigInt::one();
        for j in 0..=degree {
            let b_pow = pow_big(&b, degree - j);
            coeffs[j] = mod_norm(&(&binom * &a_pow * &b_pow), n);
            if j == 0 {
                coeffs[j] = mod_norm(&(&coeffs[j] - &p.c), n);
            }
            if j < degree {
                binom = binom * BigInt::from(degree - j) / BigInt::from(j + 1);
                a_pow = (&a_pow * &a) % n;
            }
        }
        // Normalize to monic by multiplying by a^{-e}.
        let lead_inv = mod_inv(&coeffs[degree], n)?;
        for c in coeffs.iter_mut() {
            *c = mod_norm(&(&*c * &lead_inv), n);
        }
        polys.push(coeffs);
    }

    // CRT coefficient-wise to a monic polynomial modulo N = prod n_i.
    let mut combined = vec![BigInt::zero(); degree + 1];
    let mut modulus = BigInt::one();
    for (p, coeffs) in pairs.iter().zip(polys.iter()) {
        let n = &p.n;
        let inv = mod_inv(&modulus, n)?;
        for j in 0..=degree {
            let diff = mod_norm(&(&coeffs[j] - &combined[j]), n);
            let t = mod_norm(&(&diff * &inv), n);
            combined[j] += &t * &modulus;
        }
        modulus *= n;
        for c in combined.iter_mut() {
            *c = mod_norm(c, &modulus);
        }
    }
    let min_n = pairs.iter().map(|p| p.n.clone()).min()?;
    let max_x = &min_n - BigInt::one();
    let mod_bits = modulus.bits() as f64;
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(2500);
    for m in [2usize, 3, 4, 5] {
        if std::time::Instant::now() >= deadline {
            bounds.push(format!(
                "Håstad linear-padded Coppersmith stopped at m={m}: wall-clock deadline reached"
            ));
            break;
        }
        if budget.remaining() < 1000 {
            bounds.push(format!(
                "Håstad linear-padded Coppersmith stopped at m={m}: budget exhausted"
            ));
            break;
        }
        let t_shifts = (m * degree).min(6);
        let dim = m * degree + t_shifts;
        if dim > 48 {
            break;
        }
        // Howgrave-Graham / Coppersmith bound for `dim = m*d + t` shifts:
        // log2(X) < ((2*m*dim - d*m*(m+1)) / (dim*(dim-1))) * log2(N)
        let num = (2 * m * dim).saturating_sub(degree * m * (m + 1)) as f64;
        let den = (dim * (dim - 1)) as f64;
        let hg_exp = (num / den).max(0.0);
        let hg_bits = ((hg_exp * mod_bits).floor() as usize).saturating_sub(4);
        if hg_bits == 0 {
            continue;
        }
        let hg_bound = (BigInt::one() << hg_bits).saturating_sub_floor();
        let x_bound = if hg_bound < max_x { hg_bound } else { max_x.clone() };
        let mut ops = budget.remaining().min(500_000);
        let before = ops;
        let roots = coppersmith_small_root_with_budget(
            &modulus,
            &combined,
            &x_bound,
            m,
            20_000,
            &mut ops,
            Some(deadline),
        );
        budget.used_ops = budget.used_ops.saturating_add(before - ops);
        for root in roots {
            let cand = mod_norm(&root, &modulus);
            if pairs.iter().all(|p| hastad_pair_plaintext_ok(&cand, e, p)) {
                return Some(cand);
            }
            let neg = mod_norm(&(-&root), &modulus);
            if pairs.iter().all(|p| hastad_pair_plaintext_ok(&neg, e, p)) {
                return Some(neg);
            }
        }
    }
    None
}

trait SubOneFloor {
    fn saturating_sub_floor(self) -> BigInt;
}

impl SubOneFloor for BigInt {
    fn saturating_sub_floor(self) -> BigInt {
        if self > BigInt::one() {
            self - BigInt::one()
        } else {
            BigInt::one()
        }
    }
}

fn pow_big(base: &BigInt, exp: usize) -> BigInt {
    let mut acc = BigInt::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

pub(super) fn audit_rsa_broadcast(t: &RsaBroadcastTarget, budget: &mut AttackBudget) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_broadcast".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched: Vec<String> = Vec::new();
    let mut bounds = vec![format!("RSA broadcast e={}, pairs={}", t.e, t.pairs.len())];
    let unmodeled = vec![
        "RSA linearly-padded broadcast with e > 9 or non-affine/higher-degree padding".to_string(),
        "RSA broadcast with non-coprime moduli beyond pairwise GCD".to_string(),
    ];

    if t.pairs.iter().any(|p| p.n <= BigInt::one()) {
        let msg = "RSA broadcast contains invalid modulus n <= 1".to_string();
        checks.push(CheckResult::warning("RSA broadcast validation", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    }

    // Pairwise GCD is independent of e and the Håstad pair-count threshold.
    if t.pairs.len() >= 2 {
        let gcd_cost = (t.pairs.len() as u64).saturating_mul(t.pairs.len() as u64);
        if !budget.charge(gcd_cost.max(1)) {
            bounds.push("RSA broadcast pairwise GCD skipped: budget exhausted".to_string());
            checks.push(CheckResult::skipped(
                "RSA broadcast pairwise GCD",
                "attack budget exhausted",
            ));
        } else {
            searched.push("RSA broadcast pairwise GCD".to_string());
            let mut gcd_hit = None;
            'outer: for i in 0..t.pairs.len() {
                if t.pairs[i].n <= BigInt::one() {
                    continue;
                }
                for j in (i + 1)..t.pairs.len() {
                    if t.pairs[j].n <= BigInt::one() {
                        continue;
                    }
                    let g = t.pairs[i].n.gcd(&t.pairs[j].n);
                    if g > BigInt::one() && g < t.pairs[i].n && g < t.pairs[j].n {
                        gcd_hit = Some((i, j, g));
                        break 'outer;
                    }
                }
            }
            if let Some((i, j, g)) = gcd_hit {
                let ni = &t.pairs[i].n;
                let qi = ni / &g;
                let nj = &t.pairs[j].n;
                let qj = nj / &g;
                if g > BigInt::one()
                    && qi > BigInt::one()
                    && qj > BigInt::one()
                    && &g * &qi == *ni
                    && &g * &qj == *nj
                {
                    let summary = format!(
                        "RSA broadcast moduli share a prime factor (target `{target_name}`)"
                    );
                    let w = build_witness(
                        "BRK-RSA-GCD",
                        "KeyRecovery",
                        &target_name,
                        &summary,
                        format!("shared_p=0x{:x}, q_i=0x{:x}, q_j=0x{:x}", g, qi, qj),
                        vec![
                            format!("computed gcd(n_{i}, n_{j}) > 1"),
                            format!("verified p*q_i=n_{i} and p*q_j=n_{j}"),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken(
                        "RSA broadcast pairwise GCD",
                        "BRK-RSA-GCD",
                        &summary,
                    ));
                    witnesses.push(w);
                }
            }
        }
    }

    // Deduplicate identical moduli and build a maximal pairwise-coprime subset
    // so redundant/duplicate entries never block Håstad broadcast recovery.
    let mut unique_pairs: Vec<RsaCongruence> = Vec::new();
    for pair in &t.pairs {
        if pair.n <= BigInt::one() {
            continue;
        }
        if unique_pairs.iter().all(|kept| kept.n.gcd(&pair.n).is_one()) {
            unique_pairs.push(pair.clone());
        }
    }

    if t.e < 2 {
        let msg = format!("RSA broadcast public exponent e={} is < 2 (invalid)", t.e);
        checks.push(CheckResult::warning("RSA Håstad broadcast", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    } else if witnesses.is_empty() {
        if unique_pairs.len() < t.e as usize {
            checks.push(CheckResult::skipped(
                "RSA Håstad broadcast",
                format!(
                    "need >= {} pairs (pairwise-coprime distinct moduli) for e={}, got {}",
                    t.e,
                    t.e,
                    unique_pairs.len()
                ),
            ));
        } else {
            let hastad_cost = (unique_pairs.len() as u64)
                .saturating_mul(t.e as u64)
                .max(1);
            if !budget.charge(hastad_cost) {
                bounds.push("RSA Håstad broadcast skipped: budget exhausted".to_string());
                checks.push(CheckResult::skipped(
                    "RSA Håstad broadcast",
                    "attack budget exhausted",
                ));
            } else {
                searched.push(format!(
                    "RSA Håstad broadcast CRT + exact e-th root / linear-padded monic Coppersmith (e={})",
                    t.e
                ));
                let congruences: Vec<(BigInt, BigInt)> = unique_pairs
                    .iter()
                    .map(|p| (p.c.clone(), p.n.clone()))
                    .collect();
                let e_i = t.e;
                let exact_found = hastad_crt_root_check(e_i, &congruences)
                    .filter(|m| unique_pairs.iter().all(|p| hastad_pair_plaintext_ok(m, e_i, p)));
                let (found, via_linear) = if let Some(m) = exact_found {
                    (Some(m), false)
                } else {
                    let linear = hastad_linear_padded_root(e_i, &unique_pairs, budget, &mut bounds);
                    let via_linear = linear.is_some();
                    (linear, via_linear)
                };
                if let Some(m) = found
                    && unique_pairs.iter().all(|p| hastad_pair_plaintext_ok(&m, e_i, p))
                {
                    let all_ok = t.pairs.iter().filter(|p| p.n > BigInt::one()).all(|p| hastad_pair_plaintext_ok(&m, e_i, p));
                    let summary = if via_linear {
                        format!(
                            "RSA linearly-padded broadcast message recovered for target `{target_name}` via monic CRT Coppersmith"
                        )
                    } else {
                        format!(
                            "RSA broadcast message recovered for target `{target_name}` via CRT root extraction"
                        )
                    };
                    let steps = if via_linear {
                        vec![
                            format!(
                                "normalized (a_i*x+b_i)^{e_i}-c_i monic per modulus and combined coefficients via CRT"
                            ),
                            format!(
                                "ran univariate Coppersmith small-root search and verified {} coprime congruence(s) (all_pairs_match={all_ok})",
                                unique_pairs.len()
                            ),
                        ]
                    } else {
                        vec![
                            format!("combined {} coprime congruences with CRT (e={e_i})", unique_pairs.len()),
                            format!("verified (a_i*m+b_i)^e == c_i (mod n_i) for every coprime pair (all_pairs_match={all_ok})"),
                        ]
                    };
                    let w = build_witness(
                        "BRK-RSA-HASTAD",
                        "MessageRecovery",
                        &target_name,
                        &summary,
                        format!("m=0x{:x}", m),
                        steps,
                        vec!["Use randomized OAEP padding and avoid broadcasting related plaintexts under low e to >= e recipients".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA Håstad broadcast", "BRK-RSA-HASTAD", &summary));
                    witnesses.push(w);
                } else {
                    checks.push(CheckResult::passed(
                        "RSA Håstad broadcast",
                        "CRT root / linear-padded Coppersmith search found no exact small plaintext",
                    ));
                    bounds.push(
                        "Håstad CRT exact-root and linear-padded Coppersmith checks completed without an exact small plaintext"
                            .to_string(),
                    );
                }
            }
        }
    } else {
        bounds.push(
            "Håstad broadcast not attempted: pairwise GCD already recovered shared factors"
                .to_string(),
        );
    }
    bounds.push(format!("budget used {}", budget.used_ops));
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_broadcast".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

