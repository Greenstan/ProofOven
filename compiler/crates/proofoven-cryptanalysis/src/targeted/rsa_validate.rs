//! RSA structural sanity, policy checks, and two-prime CRT validation.

use super::math_util::{find_perfect_power, is_probable_prime, mod_inv, mod_norm};
use super::rsa_validate_multi::{emit_crt_validation_result, rsa_repair, validate_multiprime_crt};
use super::types_report::{AuditPolicy, CheckResult};
use super::types_targets::RsaKeyTarget;
use super::witness_helpers::{build_witness, warning_diagnostic};
use crate::witness::AttackWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_ir::DiagnosticEnvelope;

pub(super) fn validate_rsa_structure(
    t: &RsaKeyTarget,
    name: &str,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
) -> bool {
    if t.n <= BigInt::one() || t.e <= BigInt::one() || is_probable_prime(&t.n) {
        let (reason, evidence) = if t.n <= BigInt::one() {
            (
                format!("RSA modulus n={} is <= 1 (invalid RSA key)", t.n),
                "checked structural RSA validity invariants n > 1, composite(n), and e > 1"
                    .to_string(),
            )
        } else if t.e <= BigInt::one() {
            (
                format!(
                    "RSA public exponent e={} is <= 1 (degenerate/identity encryption)",
                    t.e
                ),
                "checked structural RSA validity invariants n > 1, composite(n), and e > 1"
                    .to_string(),
            )
        } else {
            (
                format!(
                    "RSA modulus n ({}-bit) is probable prime; private key d = e^-1 mod (n - 1) is trivially recoverable without factoring",
                    t.n.bits()
                ),
                "Miller-Rabin probable-prime check confirmed n is prime (an RSA modulus must be composite)"
                    .to_string(),
            )
        };
        let w = build_witness(
            "BRK-RSA-INVALID",
            "KeyValidation",
            name,
            &reason,
            format!("n={}, e={}", t.n, t.e),
            vec![
                evidence,
                "rejected degenerate/prime/negative RSA parameters before ranking or acceptance"
                    .to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken("RSA structural sanity", "BRK-RSA-INVALID", &reason));
        witnesses.push(w);
        return false;
    }
    if let Some((base, exp)) = find_perfect_power(&t.n) {
        let reason = format!(
            "RSA modulus n ({}-bit) is a perfect power (base^{exp}); factorization is trivial via integer {exp}-th root",
            t.n.bits()
        );
        let w = build_witness(
            "BRK-RSA-INVALID",
            "KeyValidation",
            name,
            &reason,
            format!("base=0x{:x}, exp={exp}", base),
            vec![
                format!("exact integer k-th root check found base^{exp} == n"),
                "rejected perfect-power RSA modulus before ranking or acceptance".to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken("RSA structural sanity", "BRK-RSA-INVALID", &reason));
        witnesses.push(w);
        return false;
    }
    let n_bits = t.n.bits();
    let policy_ok = n_bits >= policy.min_rsa_bits as u64;
    if policy_ok {
        checks.push(CheckResult::passed(
            "RSA modulus size policy",
            format!("{n_bits}-bit modulus >= {} bits", policy.min_rsa_bits),
        ));
    } else {
        let msg = format!(
            "RSA modulus is {n_bits} bits, below policy minimum {} bits",
            policy.min_rsa_bits
        );
        let repairs = vec![format!(
            "Generate a new RSA keypair with modulus >= {} bits",
            policy.min_rsa_bits
        )];
        checks.push(CheckResult::warning("RSA modulus size policy", "W_KEY_RSA_SMALL", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_SMALL", &msg, &repairs));
    }

    if !t.e.is_odd() {
        let msg = "RSA public exponent e is even; typical RSA keys require odd e";
        checks.push(CheckResult::warning(
            "RSA public exponent parity",
            "W_KEY_RSA_EVEN_E",
            msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_RSA_EVEN_E",
            msg,
            &["Use e = 65537 (odd) and verify gcd(e, lcm(p-1,q-1)) = 1".to_string()],
        ));
    }
    true
}

fn validate_two_prime_crt(
    t: &RsaKeyTarget,
    name: &str,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
) -> bool {
    let mut crt_consistent = true;
    let p = t.p.clone().or_else(|| {
        t.q.as_ref().and_then(|q| {
            if !q.is_zero() && (&t.n % q).is_zero() {
                Some(&t.n / q)
            } else {
                None
            }
        })
    });
    let q = t.q.clone().or_else(|| {
        t.p.as_ref().and_then(|p| {
            if !p.is_zero() && (&t.n % p).is_zero() {
                Some(&t.n / p)
            } else {
                None
            }
        })
    });
    match (p, q) {
        (Some(p), Some(q)) => {
            let mut crt_scope = vec!["p*q=n", "probable primality"];
            if t.d.is_some() {
                crt_scope.push("e*d mod lcm(p-1,q-1)");
            }
            if t.dp.is_some() {
                crt_scope.push("dp checks");
            }
            if t.dq.is_some() {
                crt_scope.push("dq checks");
            }
            if t.qinv.is_some() {
                crt_scope.push("qinv checks");
            }
            if t.d.is_some() || (t.dp.is_some() && t.dq.is_some()) {
                crt_scope.push("CRT decryption probes");
            }
            searched.push(format!("RSA CRT consistency ({})", crt_scope.join(", ")));
            let mut issues: Vec<String> = Vec::new();
            let mut probed_roundtrip = 0usize;
            if p <= BigInt::one() || q <= BigInt::one() || &p * &q != t.n {
                issues.push("p*q == n failed or factor <= 1".to_string());
            } else {
                if p == q {
                    issues.push("p == q (RSA modulus is a perfect square)".to_string());
                }
                let p_prime = is_probable_prime(&p);
                let q_prime = is_probable_prime(&q);
                if !p_prime {
                    issues.push("p failed deterministic Miller-Rabin probable-prime check".to_string());
                }
                if !q_prime {
                    issues.push("q failed deterministic Miller-Rabin probable-prime check".to_string());
                }
                let p1 = &p - BigInt::one();
                let q1 = &q - BigInt::one();
                let lcm = (&p1 / p1.gcd(&q1)) * &q1;
                if !t.e.gcd(&lcm).is_one() {
                    issues.push("e is not invertible modulo lcm(p-1, q-1)".to_string());
                }
                if let Some(d) = &t.d {
                    if d <= &BigInt::zero() {
                        issues.push("private exponent d <= 0".to_string());
                    } else if !((&t.e * d - BigInt::one()) % &lcm).is_zero() {
                        issues.push("e*d == 1 mod lcm(p-1, q-1) failed".to_string());
                    }
                }
                let expected_qinv = mod_inv(&q, &p);
                if let Some(qinv) = &t.qinv {
                    match &expected_qinv {
                        Some(exp) if mod_norm(qinv, &p) == *exp => {}
                        Some(_) => issues.push("qinv != q^-1 mod p".to_string()),
                        None => issues.push("q is not invertible mod p".to_string()),
                    }
                }
                if let Some(d) = &t.d {
                    if let Some(dp) = &t.dp
                        && mod_norm(dp, &p1) != mod_norm(d, &p1)
                    {
                        issues.push("dp != d mod (p-1)".to_string());
                    }
                    if let Some(dq) = &t.dq
                        && mod_norm(dq, &q1) != mod_norm(d, &q1)
                    {
                        issues.push("dq != d mod (q-1)".to_string());
                    }
                }
                if let Some(dp) = &t.dp {
                    if dp <= &BigInt::zero() {
                        issues.push("dp <= 0".to_string());
                    } else if p1 > BigInt::one() && !mod_norm(&(&t.e * dp), &p1).is_one() {
                        issues.push("e*dp == 1 mod (p-1) failed".to_string());
                    }
                }
                if let Some(dq) = &t.dq {
                    if dq <= &BigInt::zero() {
                        issues.push("dq <= 0".to_string());
                    } else if q1 > BigInt::one() && !mod_norm(&(&t.e * dq), &q1).is_one() {
                        issues.push("e*dq == 1 mod (q-1) failed".to_string());
                    }
                }
                if issues.is_empty() && p_prime && q_prime {
                    // Independent CRT decryption round-trip. Prefer supplied
                    // CRT exponents; otherwise derive them from d.
                    let dp_eff = t
                        .dp
                        .clone()
                        .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p1)));
                    let dq_eff = t
                        .dq
                        .clone()
                        .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &q1)));
                    let qinv_eff = t.qinv.clone().or(expected_qinv);
                    if let (Some(dp), Some(dq), Some(qinv)) = (dp_eff, dq_eff, qinv_eff) {
                        let mut probes: Vec<BigInt> =
                            [2u64, 3, 5, 7, 11, 13, 17].into_iter().map(BigInt::from).collect();
                        // Always include probes > min(p, q) so m1 != m2 genuinely exercises Garner recombination.
                        probes.push(std::cmp::min(&p, &q).clone() + BigInt::one());
                        probes.push((&t.n >> 1usize) + BigInt::from(7u64));
                        for raw_m in probes {
                            let m = mod_norm(&raw_m, &t.n);
                            if m.is_zero() || (&m % &p).is_zero() || (&m % &q).is_zero() {
                                continue;
                            }
                            let c = m.modpow(&t.e, &t.n);
                            let m1 = c.modpow(&dp, &p);
                            let m2 = c.modpow(&dq, &q);
                            // Standard Garner CRT recombination with qinv == q^-1 mod p.
                            let h = mod_norm(&((&m1 - &m2) * &qinv), &p);
                            let rec = &m2 + &h * &q;
                            if mod_norm(&rec, &t.n) != m {
                                issues.push(format!(
                                    "CRT decryption round-trip failed for probe m=0x{:x}",
                                    m
                                ));
                                break;
                            }
                            probed_roundtrip += 1;
                        }
                    }
                }
            }
            let passed_detail = if probed_roundtrip > 0 {
                "p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent, CRT decryption round-trip verified"
                    .to_string()
            } else {
                "p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent (no private exponent available for CRT decryption round-trip)"
                    .to_string()
            };
            let material = format!(
                "p=0x{:x}, q=0x{:x}, issues={}",
                p,
                q,
                issues.join("; ")
            );
            crt_consistent = issues.is_empty();
            emit_crt_validation_result(
                name,
                issues,
                material,
                &passed_detail,
                policy,
                checks,
                witnesses,
                diagnostics,
            );
        }
        _ => {
            if t.p.is_some() || t.q.is_some() {
                let mut issues = Vec::new();
                let mut material_parts = Vec::new();
                if let Some(p) = &t.p {
                    material_parts.push(format!("p=0x{:x}", p));
                    if p <= &BigInt::one() {
                        issues.push("supplied p <= 1".to_string());
                    } else if !(&t.n % p).is_zero() {
                        issues.push("supplied p does not divide n".to_string());
                    }
                }
                if let Some(q) = &t.q {
                    material_parts.push(format!("q=0x{:x}", q));
                    if q <= &BigInt::one() {
                        issues.push("supplied q <= 1".to_string());
                    } else if !(&t.n % q).is_zero() {
                        issues.push("supplied q does not divide n".to_string());
                    }
                }
                if issues.is_empty() {
                    issues.push(
                        "could not derive the complementary factor from supplied p/q material"
                            .to_string(),
                    );
                }
                searched.push(
                    "RSA CRT consistency (supplied p/q factor divisibility)".to_string(),
                );
                let material = format!(
                    "{}, issues={}",
                    material_parts.join(", "),
                    issues.join("; ")
                );
                crt_consistent = issues.is_empty();
                emit_crt_validation_result(
                    name,
                    issues,
                    material,
                    "",
                    policy,
                    checks,
                    witnesses,
                    diagnostics,
                );
            } else if let Some(d) = &t.d {
                searched.push(
                    "RSA private exponent e*d decryption probe round-trip (d-only material)"
                        .to_string(),
                );
                let mut issues = Vec::new();
                if d <= &BigInt::zero() {
                    issues.push("private exponent d <= 0".to_string());
                } else {
                    for msg in [2u64, 3, 5, 7, 11, 13, 17] {
                        let m = mod_norm(&BigInt::from(msg), &t.n);
                        if m.is_zero() {
                            continue;
                        }
                        let c = m.modpow(&t.e, &t.n);
                        if c.modpow(d, &t.n) != m {
                            issues.push(format!(
                                "e*d decryption probe failed for m={msg}"
                            ));
                            break;
                        }
                    }
                }
                let extra = if t.dp.is_some() || t.dq.is_some() || t.qinv.is_some() {
                    "; dp/dq/qinv not verifiable without p/q"
                } else {
                    ""
                };
                let passed_detail = format!(
                    "private exponent d passed e*d decryption probe round-trips{extra}"
                );
                let material = format!("d=0x{:x}, issues={}", d, issues.join("; "));
                crt_consistent = issues.is_empty();
                emit_crt_validation_result(
                    name,
                    issues,
                    material,
                    &passed_detail,
                    policy,
                    checks,
                    witnesses,
                    diagnostics,
                );
            } else {
                let mut parts = Vec::new();
                if t.dp.is_some() {
                    parts.push("dp");
                }
                if t.dq.is_some() {
                    parts.push("dq");
                }
                if t.qinv.is_some() {
                    parts.push("qinv");
                }
                checks.push(CheckResult::skipped(
                    "RSA CRT key consistency",
                    format!(
                        "{} supplied without p, q, or d; cannot validate CRT exponents without factors",
                        parts.join("/")
                    ),
                ));
            }
        }
    }
    crt_consistent
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_rsa_crt(
    t: &RsaKeyTarget,
    name: &str,
    supplied_private: bool,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
) -> bool {
    if !t.primes.is_empty() {
        validate_multiprime_crt(t, name, policy, checks, witnesses, diagnostics, searched)
    } else if !supplied_private {
        checks.push(CheckResult::skipped(
            "RSA CRT key consistency",
            "no private/CRT components supplied (public-only audit)",
        ));
        true
    } else {
        validate_two_prime_crt(t, name, policy, checks, witnesses, diagnostics, searched)
    }
}
