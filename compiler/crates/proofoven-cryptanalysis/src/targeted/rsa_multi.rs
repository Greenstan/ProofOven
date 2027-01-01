//! RSA common-modulus attack and product-tree batch GCD shared-factor checks.

use super::math_util::{iroot_exact_big, mod_inv, mod_norm, verify_rsa_factors};
use super::rsa_validate_multi::rsa_repair;
use super::types_report::{AttackBudget, CheckResult, CheckStatus, TargetAuditReport};
use super::types_targets::{RsaCommonModulusTarget, RsaModuliTarget};
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

fn modpow_signed(base: &BigInt, exp: &BigInt, n: &BigInt) -> Option<BigInt> {
    let b = mod_norm(base, n);
    if exp >= &BigInt::zero() {
        Some(b.modpow(exp, n))
    } else {
        let inv = mod_inv(&b, n)?;
        Some(inv.modpow(&(-exp), n))
    }
}

pub(super) fn audit_common_modulus(
    t: &RsaCommonModulusTarget,
    budget: &mut AttackBudget,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_common_modulus".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = vec![format!(
        "RSA common-modulus e1={} bits, e2={} bits, n={} bits",
        t.e1.bits(),
        t.e2.bits(),
        t.n.bits()
    )];
    let unmodeled = vec![
        "Common-modulus with non-coprime exponents where m^gcd(e1,e2) is not a small exact root"
            .to_string(),
        "Additional side information / related-message variants beyond two congruences".to_string(),
    ];

    if t.n <= BigInt::one() || t.e1 <= BigInt::one() || t.e2 <= BigInt::one() {
        let msg = format!(
            "RSA common-modulus parameters invalid (n={}, e1={}, e2={}; all must be > 1)",
            t.n, t.e1, t.e2
        );
        checks.push(CheckResult::warning("RSA common modulus", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    } else if budget.remaining() == 0 || !budget.charge(200) {
        bounds.push("RSA common modulus attack skipped: budget exhausted".to_string());
        checks.push(CheckResult::skipped(
            "RSA common modulus",
            "attack budget exhausted",
        ));
    } else {
        // Any ciphertext sharing a non-trivial factor with n immediately factors n.
        for (label, c) in [("c1", &t.c1), ("c2", &t.c2)] {
            let g = mod_norm(c, &t.n).gcd(&t.n);
            if g > BigInt::one() && g < t.n {
                let q = &t.n / &g;
                if verify_rsa_factors(&t.n, &t.e1, &g, &q, None) {
                    let summary = format!(
                        "RSA modulus for target `{target_name}` factored via gcd({label}, n) > 1"
                    );
                    let w = build_witness(
                        "BRK-RSA-GCD",
                        "KeyRecovery",
                        &target_name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}", g, q),
                        vec![
                            format!("computed gcd({label}, n) > 1"),
                            "verified p*q == n".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken("RSA common modulus", "BRK-RSA-GCD", &summary));
                    witnesses.push(w);
                    break;
                }
            }
        }
        if witnesses.is_empty() {
            let eg = t.e1.extended_gcd(&t.e2);
            let g = eg.gcd.clone();
            searched.push(format!(
                "RSA common-modulus Bezout combination (gcd(e1,e2)={} bits)",
                g.bits()
            ));
            if let (Some(a), Some(b)) = (
                modpow_signed(&t.c1, &eg.x, &t.n),
                modpow_signed(&t.c2, &eg.y, &t.n),
            ) {
                let m_g = mod_norm(&(a * b), &t.n);
                let candidate = if g.is_one() {
                    Some(m_g)
                } else if let Ok(g_u32) = u32::try_from(&g) {
                    iroot_exact_big(&m_g, g_u32)
                } else {
                    None
                };
                if let Some(m) = candidate
                    && m.modpow(&t.e1, &t.n) == mod_norm(&t.c1, &t.n)
                    && m.modpow(&t.e2, &t.n) == mod_norm(&t.c2, &t.n)
                {
                    let summary = format!(
                        "RSA common-modulus plaintext recovered for target `{target_name}` via Bezout exponent combination"
                    );
                    let w = build_witness(
                        "BRK-RSA-COMMON-MODULUS",
                        "MessageRecovery",
                        &target_name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            "computed extended-gcd Bezout combination a*e1 + b*e2 = gcd(e1,e2) and combined c1^a * c2^b mod n"
                                .to_string(),
                            format!(
                                "verified m^e1 == c1 and m^e2 == c2 (mod n) for g={}",
                                g
                            ),
                        ],
                        vec![
                            "Never reuse the same RSA modulus with different exponents for related secrets; use distinct keys per identity"
                                .to_string(),
                        ],
                    );
                    checks.push(CheckResult::broken("RSA common modulus", "BRK-RSA-COMMON-MODULUS", &summary));
                    witnesses.push(w);
                } else {
                    checks.push(CheckResult::passed(
                        "RSA common modulus",
                        "Bezout combination did not yield a verified plaintext (gcd exponents > 1 or non-invertible ciphertext)",
                    ));
                    bounds.push(format!(
                        "RSA common-modulus combination completed without an exact verified plaintext (g={g})"
                    ));
                }
            } else {
                checks.push(CheckResult::skipped(
                    "RSA common modulus",
                    "ciphertext not invertible for negative Bezout exponent (gcd yielded no proper factor)",
                ));
            }
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_common_modulus".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

struct BatchGcdNode {
    product: BigInt,
    left: Option<Box<BatchGcdNode>>,
    right: Option<Box<BatchGcdNode>>,
    leaf: Option<usize>,
}

fn build_batch_gcd_tree(moduli: &[BigInt], lo: usize, hi: usize) -> BatchGcdNode {
    if hi - lo == 1 {
        return BatchGcdNode {
            product: moduli[lo].clone(),
            left: None,
            right: None,
            leaf: Some(lo),
        };
    }
    let mid = lo + (hi - lo) / 2;
    let left = build_batch_gcd_tree(moduli, lo, mid);
    let right = build_batch_gcd_tree(moduli, mid, hi);
    let product = &left.product * &right.product;
    BatchGcdNode {
        product,
        left: Some(Box::new(left)),
        right: Some(Box::new(right)),
        leaf: None,
    }
}

fn collect_batch_gcd_factors(
    node: &BatchGcdNode,
    rem_sq: &BigInt,
    valid: &[(usize, BigInt)],
    out: &mut [Option<BigInt>],
) {
    if let Some(local_idx) = node.leaf {
        let (orig_idx, ref ni) = valid[local_idx];
        // Bernstein remainder tree invariant: rem_sq == P mod ni^2 where ni | P.
        let q = rem_sq / ni;
        let g = ni.gcd(&q);
        if g > BigInt::one() && g < *ni {
            out[orig_idx] = Some(g);
        } else if g == *ni {
            // ni divides the product of all other moduli (cyclic shared-prime cover
            // such as [p1*p2, p2*p3, p3*p1], exact duplicate, or divisor).
            // Fall back to pairwise GCD for this leaf, preferring a proper factor.
            let mut dup_or_div: Option<BigInt> = None;
            for (j, (_, nj)) in valid.iter().enumerate() {
                if j == local_idx {
                    continue;
                }
                let gp = ni.gcd(nj);
                if gp > BigInt::one() && gp < *ni {
                    out[orig_idx] = Some(gp);
                    return;
                }
                if gp == *ni {
                    dup_or_div = Some(gp);
                }
            }
            out[orig_idx] = dup_or_div;
        }
        return;
    }
    if let (Some(left), Some(right)) = (&node.left, &node.right) {
        let left_sq = &left.product * &left.product;
        let right_sq = &right.product * &right.product;
        let left_rem = rem_sq % &left_sq;
        let right_rem = rem_sq % &right_sq;
        collect_batch_gcd_factors(left, &left_rem, valid, out);
        collect_batch_gcd_factors(right, &right_rem, valid, out);
    }
}

/// Bernstein product/remainder-tree batch GCD modulo `n_i^2`: returns for each
/// modulus `> 1` a non-trivial gcd with the product of all other valid moduli
/// (or `Some(n_i)` for exact duplicates/divisors when no proper factor exists).
/// Invalid entries (`<= 1`) are skipped without aborting the batch.
pub fn batch_gcd_shared_factors(moduli: &[BigInt]) -> Vec<Option<BigInt>> {
    let mut out = vec![None; moduli.len()];
    let valid: Vec<(usize, BigInt)> = moduli
        .iter()
        .enumerate()
        .filter(|(_, m)| **m > BigInt::one())
        .map(|(i, m)| (i, m.clone()))
        .collect();
    if valid.len() < 2 {
        return out;
    }
    let valid_moduli: Vec<BigInt> = valid.iter().map(|(_, m)| m.clone()).collect();
    let tree = build_batch_gcd_tree(&valid_moduli, 0, valid_moduli.len());
    // At the root, P == P mod P^2 since P >= 2.
    collect_batch_gcd_factors(&tree, &tree.product, &valid, &mut out);
    out
}

pub(super) fn audit_rsa_moduli(t: &RsaModuliTarget, budget: &mut AttackBudget) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_moduli".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = vec![format!("pairwise GCD over {} moduli", t.moduli.len())];
    let unmodeled = vec!["General-purpose large-integer factoring (NFS/ECM)".to_string()];

    let invalid_count = t.moduli.iter().filter(|m| **m <= BigInt::one()).count();
    if invalid_count > 0 {
        let msg = format!(
            "{invalid_count} invalid modulus entry/entries (<= 1) in `{target_name}`; skipped invalid entries and still audited remaining moduli"
        );
        checks.push(CheckResult::warning("RSA batch-GCD validation", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    }

    let pair_count = t.moduli.len().saturating_mul(t.moduli.len().saturating_sub(1)) / 2;
    if pair_count > 0 && budget.charge(t.moduli.len().saturating_mul(16).max(1) as u64) {
        searched.push("RSA product-tree batch-GCD (Bernstein remainder tree mod n^2) shared-prime scan".to_string());
        let shared = batch_gcd_shared_factors(&t.moduli);
        for (i, g_opt) in shared.into_iter().enumerate() {
            let ni = &t.moduli[i];
            if let Some(g) = g_opt {
                if g > BigInt::one() && &g < ni {
                    let qi = ni / &g;
                    if &g * &qi == *ni {
                        let summary = format!(
                            "Shared RSA factor recovered for modulus {i} in `{target_name}`"
                        );
                        let w = build_witness(
                            "BRK-RSA-GCD",
                            "KeyRecovery",
                            &target_name,
                            &summary,
                            format!("shared_p=0x{:x}, q_i=0x{:x}", g, qi),
                            vec![
                                format!("remainder-tree batch-GCD gcd(n_{i}, product of other moduli) > 1"),
                                "verified shared factor * cofactor == n_i".to_string(),
                            ],
                            rsa_repair(),
                        );
                        checks.push(CheckResult::broken("RSA batch-GCD", "BRK-RSA-GCD", &summary));
                        witnesses.push(w);
                    }
                } else if &g == ni && *ni > BigInt::one() {
                    let dup_idx = t
                        .moduli
                        .iter()
                        .enumerate()
                        .find(|(j, m)| *j != i && **m == *ni)
                        .map(|(j, _)| j);
                    let summary = if let Some(j) = dup_idx {
                        format!(
                            "Duplicate RSA modulus detected at indices {i} and {j} in `{target_name}` (not a factoring/key-recovery break: gcd(n_i, n_j) == n_i)"
                        )
                    } else {
                        format!(
                            "RSA modulus {i} in `{target_name}` divides another supplied modulus (not a nontrivial factor: 1 < g < n required)"
                        )
                    };
                    checks.push(CheckResult::warning(
                        "RSA batch-GCD",
                        "W_KEY_RSA_DUPLICATE",
                        &summary,
                    ));
                    diagnostics.push(warning_diagnostic(
                        "W_KEY_RSA_DUPLICATE",
                        &summary,
                        &rsa_repair(),
                    ));
                }
            }
        }
    } else if pair_count > 0 {
        bounds.push("RSA batch-GCD skipped: attack budget exhausted".to_string());
        checks.push(CheckResult::skipped(
            "RSA batch-GCD",
            "attack budget exhausted",
        ));
    }
    if pair_count == 0 {
        checks.push(CheckResult::skipped(
            "RSA batch-GCD",
            "need at least 2 moduli",
        ));
    } else if witnesses.is_empty() && !checks.iter().any(|c| matches!(c.status, CheckStatus::Skipped { .. })) {
        checks.push(CheckResult::passed(
            "RSA batch-GCD",
            "no shared prime found among supplied moduli",
        ));
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_moduli".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

