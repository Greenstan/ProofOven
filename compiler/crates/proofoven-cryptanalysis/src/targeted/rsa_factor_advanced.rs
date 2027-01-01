//! Advanced RSA factoring and fault checks: Bellcore CRT fault, Boneh-Durfee,
//! CFRAC, SQUFOF, Pollard p-1/p+1/rho, Lenstra ECM, and ROCA fingerprint.

use super::math_util::verify_rsa_factors;
use super::rsa_factor_basic::try_supplied_secret_factor;
use super::rsa_validate_multi::rsa_repair;
use super::types_report::{AttackBudget, CheckResult};
use super::types_targets::RsaKeyTarget;
use super::witness_helpers::{build_witness, warning_diagnostic};
use crate::witness::AttackWitness;
use num_bigint::BigInt;
use proofoven_ir::DiagnosticEnvelope;
use proofoven_lattice::{
    bellcore_fault_factor, boneh_durfee_factor_with_deadline, cfrac_factor, ecm_factor,
    pollard_pm1_factor, pollard_rho_factor, roca_fingerprint, squfof_factor,
    williams_pp1_factor,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn rsa_factor_advanced(
    t: &RsaKeyTarget,
    name: &str,
    n_bits: u64,
    budget: &mut AttackBudget,
    budget_skipped: &mut bool,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) {
    // Bellcore/CRT fault attack on a faulty signature.
    if let Some(fs) = &t.faulty_signature {
        let msg = t.message.clone().or_else(|| {
            t.signature
                .as_ref()
                .map(|sig| sig.modpow(&t.e, &t.n))
        });
        if let Some(m) = msg {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                *budget_skipped = true;
                bounds.push("RSA Bellcore fault attack skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA Bellcore CRT fault attack (gcd(s_faulty^e - m, n))".to_string());
                let pair = bellcore_fault_factor(&t.n, &t.e, fs, &m);
                try_supplied_secret_factor(
                    t,
                    name,
                    "BRK-RSA-BELLCORE",
                    "RSA Bellcore CRT fault",
                    &format!("RSA factors recovered for target `{name}` via Bellcore CRT fault attack"),
                    vec![
                        "computed gcd(s_faulty^e - m, n)".to_string(),
                        "verified recovered factors multiply to n".to_string(),
                    ],
                    pair,
                    checks,
                    witnesses,
                );
            }
        } else {
            bounds.push("RSA Bellcore fault attack not attempted: faulty_signature supplied without message or valid signature".to_string());
        }
    }

    // Boneh-Durfee small private exponent (d < N^0.292) via Herrmann-May
    // unravelled linearization + adaptive high-precision LLL + exact resultant.
    let only_wiener_witness = !witnesses.is_empty()
        && witnesses.iter().all(|w| w.attack_id == "BRK-RSA-WIENER");
    // Since e*d = 1 + k*phi(N) > N/2 for k >= 1, d < N^0.292 requires e > N^0.708 / 2.
    let small_d_feasible =
        (t.e.bits() as f64) + 1.0 >= 0.68 * (n_bits as f64);
    if (witnesses.is_empty() || only_wiener_witness) && small_d_feasible {
        if budget.remaining() < 1000 {
            *budget_skipped = true;
            bounds.push("RSA Boneh-Durfee small-d lattice skipped: budget exhausted".to_string());
        } else {
            let attempts = [
                (0.16f64, 2usize, 0usize),
                (0.18f64, 2usize, 0usize),
                (0.20f64, 2usize, 0usize),
                (0.22f64, 2usize, 0usize),
                (0.24f64, 2usize, 0usize),
                (0.26f64, 2usize, 0usize),
                (0.265f64, 5usize, 2usize),
                (0.27f64, 6usize, 2usize),
                (0.275f64, 7usize, 3usize),
                (0.28f64, 2usize, 0usize),
                (0.292f64, 2usize, 0usize),
                (0.292f64, 3usize, 1usize),
                (0.292f64, 4usize, 2usize),
            ];
            let bd_deadline =
                std::time::Instant::now() + std::time::Duration::from_millis(3500);
            let mut bd_found = None;
            let mut bd_attempted = false;
            let mut bd_high_m_skipped = false;
            for (delta, m, tt) in attempts {
                if m >= 6 && n_bits > 512 {
                    bd_high_m_skipped = true;
                    continue;
                }
                if std::time::Instant::now() >= bd_deadline {
                    *budget_skipped = true;
                    bounds.push(
                        "RSA Boneh-Durfee small-d lattice stopped: wall-clock deadline reached"
                            .to_string(),
                    );
                    break;
                }
                if budget.remaining() < 1000 {
                    *budget_skipped = true;
                    bounds.push(
                        "RSA Boneh-Durfee small-d lattice stopped: budget exhausted".to_string(),
                    );
                    break;
                }
                let mut ops = budget.remaining().min(10_000_000);
                let before = ops;
                let found = boneh_durfee_factor_with_deadline(
                    &t.n,
                    &t.e,
                    delta,
                    m,
                    tt,
                    &mut ops,
                    Some(bd_deadline),
                );
                budget.used_ops = budget.used_ops.saturating_add(before - ops);
                if !bd_attempted {
                    searched.push(format!(
                        "RSA Boneh-Durfee small-d Herrmann-May unravelled LLL + resultant (d < N^delta up to 0.292, m up to 7)"
                    ));
                    bd_attempted = true;
                }
                if let Some(w) = found {
                    bd_found = Some(w);
                    break;
                }
            }
            if bd_high_m_skipped {
                bounds.push(format!(
                    "RSA Boneh-Durfee m >= 6 skipped: modulus {n_bits} bits exceeds 512-bit cap for high-degree lattice reduction"
                ));
            }
            if let Some(w) = bd_found {
                if verify_rsa_factors(&t.n, &t.e, &w.p, &w.q, Some(&w.d)) {
                    let summary = format!(
                        "RSA small private exponent recovered for target `{name}` via Boneh-Durfee"
                    );
                    let wit = build_witness(
                        "BRK-RSA-BONEH-DURFEE",
                        "KeyRecovery",
                        name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", w.p, w.q, w.d),
                        vec![
                            "constructed Herrmann-May (u,x,y) shift lattice with unravelled relation x*y = u - 1".to_string(),
                            "reduced with high-precision LLL, extracted degree-1 relation or bivariate resultant root, and verified p*q=n and e*d mod lcm(p-1,q-1)=1".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken(
                        "RSA Boneh-Durfee small-d",
                        "BRK-RSA-BONEH-DURFEE",
                        &summary,
                    ));
                    witnesses.push(wit);
                }
            }
        }
    } else if witnesses.is_empty() || only_wiener_witness {
        bounds.push(format!(
            "RSA Boneh-Durfee small-d skipped: e ({} bits) too small for d < N^0.292 on {n_bits}-bit modulus",
            t.e.bits()
        ));
    }

    // Deterministic CFRAC (continued-fraction factorization) for small/moderate moduli.
    if t.n.bits() > 96 {
        bounds.push(format!(
            "RSA CFRAC skipped: modulus {} bits exceeds deterministic factor-base cap 96 bits",
            t.n.bits()
        ));
    } else if witnesses.is_empty() {
        if budget.remaining() == 0 || !budget.charge(500) {
            *budget_skipped = true;
            bounds.push("RSA CFRAC skipped: budget exhausted".to_string());
        } else {
            searched.push("RSA CFRAC continued-fraction smooth-relation search (factor base primes <= 2000)".to_string());
            let mut ops = budget.remaining().min(1_000_000);
            let before = ops;
            let pair = cfrac_factor(&t.n, &mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let summary = format!("RSA factor recovered for target `{name}` via CFRAC");
                let w = build_witness(
                    "BRK-RSA-CFRAC",
                    "KeyRecovery",
                    name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![
                        "collected smooth continued-fraction convergents and solved GF(2) parity dependency"
                            .to_string(),
                        "verified p*q == n".to_string(),
                    ],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA CFRAC", "BRK-RSA-CFRAC", &summary));
                witnesses.push(w);
            }
        }
    }

    // SQUFOF for 64-bit moduli.
    if t.n.bits() > 64 {
        bounds.push("RSA SQUFOF skipped: modulus exceeds 64-bit domain".to_string());
    } else if witnesses.is_empty() {
        if budget.remaining() == 0 || !budget.charge(200) {
            *budget_skipped = true;
            bounds.push("RSA SQUFOF skipped: budget exhausted".to_string());
        } else {
            searched.push("RSA SQUFOF (64-bit square forms factorization)".to_string());
            let mut ops = budget.remaining().min(1_000_000);
            let before = ops;
            let pair = squfof_factor(&t.n, &mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let summary = format!("RSA factor recovered for target `{name}` via SQUFOF");
                let w = build_witness(
                    "BRK-RSA-SQUFOF",
                    "KeyRecovery",
                    name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![
                        "ran deterministic Shanks SQUFOF continued-fraction square forms".to_string(),
                        "verified p*q == n".to_string(),
                    ],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA SQUFOF", "BRK-RSA-SQUFOF", &summary));
                witnesses.push(w);
            }
        }
    }

    // Additional deterministic integer factoring methods: Pollard p-1, Williams
    // p+1, Pollard rho, SQUFOF-style Fermat continuation, and ECM.
    let factoring_cap_bits = 256u64;
    if t.n.bits() > factoring_cap_bits {
        let reason = format!(
            "modulus {} bits exceeds deterministic cap {} bits",
            t.n.bits(),
            factoring_cap_bits
        );
        bounds.push(format!(
            "RSA Pollard p-1/p+1/rho/ECM factoring skipped: {reason}"
        ));
        checks.push(CheckResult::skipped("RSA Pollard/ECM factoring", reason));
    } else if witnesses.is_empty() {
        let attempt_factor = |attack_code: &str,
                                  check_name: &str,
                                  summary: &str,
                                  steps: Vec<String>,
                                  cost: u64,
                                  f: &mut dyn FnMut(&mut u64) -> Option<(BigInt, BigInt)>,
                                  budget: &mut AttackBudget,
                                  budget_skipped: &mut bool,
                                  bounds: &mut Vec<String>,
                                  searched: &mut Vec<String>,
                                  checks: &mut Vec<CheckResult>,
                                  witnesses: &mut Vec<AttackWitness>| {
            if *budget_skipped
                || witnesses.iter().any(|w| w.attack_id == attack_code)
            {
                return;
            }
            if budget.remaining() == 0 || !budget.charge(cost) {
                *budget_skipped = true;
                bounds.push(format!("{check_name} skipped: budget exhausted"));
                return;
            }
            searched.push(check_name.to_string());
            let mut ops = budget.remaining().min(2_000_000);
            let before = ops;
            let pair = f(&mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let w = build_witness(
                    attack_code,
                    "KeyRecovery",
                    name,
                    summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    steps,
                    rsa_repair(),
                );
                checks.push(CheckResult::broken(check_name, attack_code, summary));
                witnesses.push(w);
            }
        };

        attempt_factor(
            "BRK-RSA-POLLARD-PM1",
            "RSA Pollard p-1 factoring (B1=10000, B2=100000)",
            &format!("RSA factor recovered for target `{name}` via Pollard p-1"),
            vec!["computed stage-1/stage-2 exponent multiples and gcd(a^M - 1, n)".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| pollard_pm1_factor(&t.n, 10_000, 100_000, ops),
            budget,
            budget_skipped,
            bounds,
            searched,
            checks,
            witnesses,
        );
        attempt_factor(
            "BRK-RSA-WILLIAMS-PP1",
            "RSA Williams p+1 factoring (B1=10000)",
            &format!("RSA factor recovered for target `{name}` via Williams p+1"),
            vec!["evaluated Lucas V_M(seed) mod n over primorial exponent and gcd(V-2, n)".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| williams_pp1_factor(&t.n, 10_000, ops),
            budget,
            budget_skipped,
            bounds,
            searched,
            checks,
            witnesses,
        );
        attempt_factor(
            "BRK-RSA-POLLARD-RHO",
            "RSA Pollard rho factoring",
            &format!("RSA factor recovered for target `{name}` via Pollard rho"),
            vec!["ran deterministic Brent cycle detection with fixed seeds".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| {
                for seed in 1..=32u64 {
                    if *ops == 0 {
                        return None;
                    }
                    if let Some(pair) = pollard_rho_factor(&t.n, seed, ops) {
                        return Some(pair);
                    }
                }
                None
            },
            budget,
            budget_skipped,
            bounds,
            searched,
            checks,
            witnesses,
        );
        attempt_factor(
            "BRK-RSA-ECM",
            "RSA Lenstra ECM factoring (B1=2000, 24 curves)",
            &format!("RSA factor recovered for target `{name}` via deterministic ECM"),
            vec!["evaluated Montgomery/Suyama curves over primitive stage-1 exponent".to_string(), "verified p*q == n".to_string()],
            20_000,
            &mut |ops| ecm_factor(&t.n, 2000, 24, ops),
            budget,
            budget_skipped,
            bounds,
            searched,
            checks,
            witnesses,
        );
    }

    // ROCA/Infineon RSALib fingerprint (warning only; exact per-prime CRT across M_15,
    // microseconds runtime for all modulus sizes 512..4096+ bits).
    if budget.charge(1000) {
        searched.push("RSA ROCA/Infineon RSALib residue fingerprint".to_string());
        if roca_fingerprint(&t.n) {
            let msg = format!(
                "RSA modulus for `{name}` matches the ROCA/Infineon RSALib subgroup fingerprint (heuristic, not a proof)"
            );
            checks.push(CheckResult::warning(
                "RSA ROCA fingerprint",
                "W_KEY_ROCA_FINGERPRINT",
                &msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_ROCA_FINGERPRINT",
                &msg,
                &["Replace the key; Infineon RSALib-generated RSA keys are practically factorable (ROCA, CVE-2017-15361)".to_string()],
            ));
        }
    }
}
