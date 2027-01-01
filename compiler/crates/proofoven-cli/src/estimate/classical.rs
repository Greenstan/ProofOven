use super::render::to_est_metric;
use proofoven_estimators::{AttackEstimate, SchemeEstimate};
use proofoven_ir::assumptions::lookup_stdlib_primitive_name;
use proofoven_ir::primitives::{all_primitives, PrimitiveKind, PrimitiveStatus};
use proofoven_prover::{estimate_gnfs, estimate_pollard_rho, estimate_symmetric, SecurityMetric};

pub(super) fn estimate_classical_fallback(
    scheme: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> Option<SchemeEstimate> {
    let norm = scheme.trim().to_ascii_lowercase().replace('_', "-");
    let est_metric = to_est_metric(metric);

    if let Some(prim) =
        lookup_stdlib_primitive_name(&norm).and_then(|canon| all_primitives().iter().find(|p| p.name == canon))
    {
        if prim.status == PrimitiveStatus::Broken {
            let label = format!("Broken ({})", prim.name);
            return Some(SchemeEstimate {
                scheme: scheme.to_string(),
                family: "Broken".to_string(),
                classical_bits: 0.0,
                quantum_bits: 0.0,
                bottleneck: label.clone(),
                attacks: vec![AttackEstimate {
                    attack: label,
                    classical_bits: 0.0,
                    quantum_bits: 0.0,
                    block_size_beta: None,
                    notes: prim.broken_assumption.to_string(),
                }],
                metric: est_metric,
                target_bits,
                meets_target: false,
            });
        }
    }

    if let Some(bits_str) = norm.strip_prefix("rsa-")
        && !bits_str.is_empty()
        && bits_str.chars().all(|c| c.is_ascii_digit())
        && let Ok(mod_bits) = bits_str.parse::<f64>()
        && mod_bits.is_finite()
        && mod_bits >= 1.0
        && mod_bits <= 1_000_000.0
    {
        let (classical, q_bits) = estimate_gnfs(mod_bits);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "RSA/GNFS".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Shor's algorithm".to_string()
            } else {
                "GNFS".to_string()
            },
            attacks: vec![AttackEstimate {
                attack: "GNFS / Shor".to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("RSA-{mod_bits:.0} modulus"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    if matches!(
        norm.as_str(),
        "ristretto255"
            | "curve25519"
            | "ed25519"
            | "p256"
            | "p-256"
            | "secp256r1"
            | "secp256k1"
            | "p384"
            | "p-384"
            | "p521"
            | "p-521"
            | "bls12-381"
            | "bn254"
    ) {
        let (classical, q_bits, label) = estimate_pollard_rho(&norm);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "EllipticCurve/DLog".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Shor's ECDLP".to_string()
            } else {
                label.to_string()
            },
            attacks: vec![AttackEstimate {
                attack: label.to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("Generic group / Pollard rho on {scheme}"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    let is_symmetric_primitive = lookup_stdlib_primitive_name(&norm)
        .and_then(|canon| all_primitives().iter().find(|p| p.name == canon))
        .is_some_and(|p| {
            matches!(
                p.kind,
                PrimitiveKind::Aead
                    | PrimitiveKind::BlockCipher
                    | PrimitiveKind::StreamCipher
                    | PrimitiveKind::SymEncMode
                    | PrimitiveKind::Hash
                    | PrimitiveKind::Mac
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::PuncturedPrf
            )
        });
    let is_explicit_symmetric_alias = matches!(
        norm.as_str(),
        "aes-128"
            | "aes128"
            | "aes-192"
            | "aes192"
            | "aes-256"
            | "aes256"
            | "chacha20"
            | "chacha20-poly1305"
            | "sha-256"
            | "sha256"
            | "sha-512"
            | "sha512"
            | "sha3-256"
            | "sha3-512"
            | "blake3"
            | "ascon"
    );
    if is_symmetric_primitive || is_explicit_symmetric_alias {
        let (classical, q_bits, label) = estimate_symmetric(&norm, None);
        let eff = if quantum { q_bits } else { classical };
        return Some(SchemeEstimate {
            scheme: scheme.to_string(),
            family: "Symmetric".to_string(),
            classical_bits: classical,
            quantum_bits: q_bits,
            bottleneck: if quantum {
                "Grover's search".to_string()
            } else {
                label.to_string()
            },
            attacks: vec![AttackEstimate {
                attack: label.to_string(),
                classical_bits: classical,
                quantum_bits: q_bits,
                block_size_beta: None,
                notes: format!("Symmetric primitive {scheme}"),
            }],
            metric: est_metric,
            target_bits,
            meets_target: eff > 0.0 && eff + 1e-6 >= target_bits,
        });
    }

    None
}
