//! RSA repair guidance, CRT validation emission, and multi-prime CRT checks.

use super::math_util::{is_probable_prime, mod_inv, mod_norm};
use super::types_report::{AuditPolicy, CheckResult};
use super::types_targets::RsaKeyTarget;
use super::witness_helpers::{build_witness, warning_diagnostic};
use crate::witness::AttackWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_ir::DiagnosticEnvelope;

pub(super) fn rsa_repair() -> Vec<String> {
    vec![
        "Use RSA-3072+ (or RSA-2048 with a strict policy margin) generated with independent random primes and e = 65537".to_string(),
        "Never use small private exponents d < N^0.29 or shared primes across keys".to_string(),
    ]
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_crt_validation_result(
    name: &str,
    issues: Vec<String>,
    material: String,
    passed_detail: &str,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
) {
    if issues.is_empty() {
        checks.push(CheckResult::passed(
            "RSA CRT key consistency",
            passed_detail,
        ));
        return;
    }
    let issue_text = issues.join("; ");
    if policy.require_private_key_consistency {
        let summary =
            format!("RSA CRT key validation failed for target `{name}`: {issue_text}");
        let w = build_witness(
            "BRK-RSA-CRT",
            "KeyValidation",
            name,
            &summary,
            material,
            vec![
                format!("independently checked supplied RSA/CRT material: {issue_text}"),
                "rejected inconsistent private/CRT material before key acceptance".to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken(
            "RSA CRT key consistency",
            "BRK-RSA-CRT",
            &summary,
        ));
        witnesses.push(w);
    } else {
        let msg = format!(
            "RSA private/CRT material is inconsistent for `{name}`: {issue_text}"
        );
        checks.push(CheckResult::warning(
            "RSA CRT key consistency",
            "W_KEY_CRT_INCONSISTENT",
            &msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_CRT_INCONSISTENT",
            &msg,
            &rsa_repair(),
        ));
    }
}


pub(super) fn validate_multiprime_crt(
    t: &RsaKeyTarget,
    name: &str,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
) -> bool {
    let crt_consistent;
    let k = t.primes.len();
    let mut crt_scope = vec!["product(primes)=n", "probable primality"];
    if t.d.is_some() {
        crt_scope.push("e*d mod lcm(p_i-1)");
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
    crt_scope.push("decryption probes");
    searched.push(format!(
        "RSA multi-prime CRT consistency ({} primes: {})",
        k,
        crt_scope.join(", ")
    ));
    let mut issues: Vec<String> = Vec::new();
    let mut material = String::new();
    if k < 2 {
        issues.push("multi-prime factor list requires at least 2 primes".to_string());
    }
    let mut product = BigInt::one();
    let mut first_two_prime = true;
    for (idx, p) in t.primes.iter().enumerate() {
        product *= p;
        if p <= &BigInt::one() {
            issues.push(format!("prime[{idx}] <= 1"));
            if idx < 2 {
                first_two_prime = false;
            }
        } else if !is_probable_prime(p) {
            issues.push(format!("prime[{idx}] failed deterministic Miller-Rabin probable-prime check"));
            if idx < 2 {
                first_two_prime = false;
            }
        }
        for prev in &t.primes[..idx] {
            if prev == p {
                issues.push(format!("duplicate prime factor at index {idx}"));
                break;
            }
        }
    }
    if product != t.n {
        issues.push("product(primes) == n failed".to_string());
    }
    let mut lcm = BigInt::one();
    for p in &t.primes {
        if p > &BigInt::one() {
            let pm1 = p - BigInt::one();
            lcm = (&lcm / lcm.gcd(&pm1)) * &pm1;
        }
    }
    if let Some(d) = &t.d {
        if d <= &BigInt::zero() {
            issues.push("private exponent d <= 0".to_string());
        } else if !((&t.e * d - BigInt::one()) % &lcm).is_zero() {
            issues.push("e*d == 1 mod lcm(p_i-1) failed".to_string());
        }
    }
    // Validate supplied PKCS#1 CRT fields (dp, dq, qinv) against primes[0] and primes[1].
    if k >= 2 && t.primes[0] > BigInt::one() && t.primes[1] > BigInt::one() {
        let p0 = &t.primes[0];
        let p1 = &t.primes[1];
        let p0_1 = p0 - BigInt::one();
        let p1_1 = p1 - BigInt::one();
        let expected_qinv = mod_inv(p1, p0);
        if let Some(qinv) = &t.qinv {
            match &expected_qinv {
                Some(exp) if mod_norm(qinv, p0) == *exp => {}
                Some(_) => issues.push("qinv != q^-1 mod p".to_string()),
                None => issues.push("q is not invertible mod p".to_string()),
            }
        }
        if let Some(d) = &t.d {
            if let Some(dp) = &t.dp
                && mod_norm(dp, &p0_1) != mod_norm(d, &p0_1)
            {
                issues.push("dp != d mod (p-1)".to_string());
            }
            if let Some(dq) = &t.dq
                && mod_norm(dq, &p1_1) != mod_norm(d, &p1_1)
            {
                issues.push("dq != d mod (q-1)".to_string());
            }
        }
        if let Some(dp) = &t.dp {
            if dp <= &BigInt::zero() {
                issues.push("dp <= 0".to_string());
            } else if p0_1 > BigInt::one() && !mod_norm(&(&t.e * dp), &p0_1).is_one() {
                issues.push("e*dp == 1 mod (p-1) failed".to_string());
            }
        }
        if let Some(dq) = &t.dq {
            if dq <= &BigInt::zero() {
                issues.push("dq <= 0".to_string());
            } else if p1_1 > BigInt::one() && !mod_norm(&(&t.e * dq), &p1_1).is_one() {
                issues.push("e*dq == 1 mod (q-1) failed".to_string());
            }
        }
        if issues.is_empty() && first_two_prime {
            let dp_eff = t
                .dp
                .clone()
                .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p0_1)));
            let dq_eff = t
                .dq
                .clone()
                .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p1_1)));
            let qinv_eff = t.qinv.clone().or(expected_qinv);
            if (t.dp.is_some() || t.dq.is_some() || t.qinv.is_some())
                && let (Some(dp), Some(dq), Some(qinv)) = (dp_eff, dq_eff, qinv_eff)
            {
                let n01 = p0 * p1;
                let mut probes: Vec<BigInt> =
                    [2u64, 3, 5, 7, 11, 13, 17].into_iter().map(BigInt::from).collect();
                probes.push(std::cmp::min(p0, p1).clone() + BigInt::one());
                probes.push((&n01 >> 1usize) + BigInt::from(7u64));
                for raw_m in probes {
                    let m = mod_norm(&raw_m, &n01);
                    if m.is_zero() || (&m % p0).is_zero() || (&m % p1).is_zero() {
                        continue;
                    }
                    let c = m.modpow(&t.e, &n01);
                    let m1 = c.modpow(&dp, p0);
                    let m2 = c.modpow(&dq, p1);
                    let h = mod_norm(&((&m1 - &m2) * &qinv), p0);
                    let rec = &m2 + &h * p1;
                    if mod_norm(&rec, &n01) != m {
                        issues.push(format!(
                            "multi-prime CRT Garner recombination failed for probe m=0x{:x}",
                            m
                        ));
                        break;
                    }
                }
            }
        }
    }
    if issues.is_empty() {
        let probe_d = t.d.clone().or_else(|| mod_inv(&t.e, &lcm));
        if probe_d.is_none() {
            issues.push("e is not invertible modulo lcm(p_i-1)".to_string());
        } else if let Some(d) = &probe_d {
            for msg in [2u64, 3, 5, 7, 11, 13, 17] {
                let m = mod_norm(&BigInt::from(msg), &t.n);
                if !m.gcd(&t.n).is_one() {
                    continue;
                }
                let c = m.modpow(&t.e, &t.n);
                if c.modpow(d, &t.n) != m {
                    issues.push(format!(
                        "multi-prime decryption probe failed for m={msg}"
                    ));
                    break;
                }
            }
        }
    }
    material.push_str(
        &t.primes
            .iter()
            .enumerate()
            .map(|(i, p)| format!("p{i}=0x{:x}", p))
            .collect::<Vec<_>>()
            .join(", "),
    );
    material.push_str(&format!(", issues={}", issues.join("; ")));
    let passed_detail = format!(
        "product of {k} probable primes == n, supplied e*d/dp/dq/qinv relations and decryption round-trips verified"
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
    crt_consistent
}
