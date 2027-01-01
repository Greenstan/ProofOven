use super::catalog::expand_cap_closure;
use super::query::{ResolveOutcome, ResolveQuery, ThreatLevel};
use crate::primitives::{CapTag, ViewTrait};

// ---------------------------------------------------------------------------
// Theoretical Impossibility Detector (Upward-Closed)
// ---------------------------------------------------------------------------

pub(super) fn check_theoretical_impossibility(query: &ResolveQuery) -> Option<ResolveOutcome> {
    let mut effective_req = query.required_caps.clone();
    match query.threat {
        Some(ThreatLevel::Unbounded) => {
            if !effective_req.contains(&CapTag::UnconditionalIt) {
                effective_req.push(CapTag::UnconditionalIt);
            }
        }
        Some(ThreatLevel::Qpt) => {
            if !effective_req.contains(&CapTag::PqSafe) {
                effective_req.push(CapTag::PqSafe);
            }
        }
        _ => {}
    }
    let req_closure = expand_cap_closure(&effective_req);

    // 1. Contradictory `properties` vs `forbid` (including transitive implications)
    for &forb in &query.forbidden_caps {
        if req_closure.contains(&forb) {
            return Some(ResolveOutcome::Impossible {
                code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
                theorem_ref: "Logical Contradiction (properties ∩ forbid != ∅)".to_string(),
                reason: format!(
                    "Required properties (under monotonic closure) imply {}, which is explicitly forbidden",
                    forb.label()
                ),
            });
        }
    }

    // 2. Quantum-broken + PQ-safe / QPT / positive quantum bits contradiction
    if req_closure.contains(&CapTag::QuantumBroken)
        && (req_closure.contains(&CapTag::PqSafe)
            || matches!(query.threat, Some(ThreatLevel::Qpt | ThreatLevel::Unbounded))
            || query.min_quantum_bits.is_some_and(|b| b > 0))
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Quantum Security Contradiction (Shor-broken vs Post-Quantum)".to_string(),
            reason: "A primitive cannot simultaneously be QUANTUM_BROKEN and satisfy post-quantum / QPT security".to_string(),
        });
    }

    // 3. Deterministic encryption + IND-CPA impossibility (Goldwasser-Micali 1984)
    let is_det = req_closure.contains(&CapTag::Deterministic)
        || query.required_views.contains(&ViewTrait::DeterministicApi);
    let is_enc_ind_cpa = req_closure.contains(&CapTag::IndCpa)
        && !query.required_views.contains(&ViewTrait::PublicNonce);
    // Note: deterministic encryption (no nonce/randomness) cannot achieve IND-CPA.
    // Even if PublicNonce is present, explicitly requesting `CapTag::Deterministic` + `IND_CPA`
    // is a direct theoretical contradiction!
    if (req_closure.contains(&CapTag::Deterministic) && req_closure.contains(&CapTag::IndCpa))
        || (is_det && is_enc_ind_cpa)
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Goldwasser-Micali (1984): Deterministic Encryption vs IND-CPA".to_string(),
            reason: "Deterministic encryption leaks equality of repeated plaintexts and can never satisfy IND-CPA (or IND-CCA/AEAD)".to_string(),
        });
    }

    // 4. Unconditionally secure publicly verifiable digital signatures impossibility
    let has_pub_ver_sig = req_closure.contains(&CapTag::PublicVerifiableSig)
        || (req_closure.contains(&CapTag::DigitalSignature)
            && query.required_views.contains(&ViewTrait::PubliclyVerifiable));
    if has_pub_ver_sig && req_closure.contains(&CapTag::UnconditionalIt) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Chaum-Roijakkers / Information-Theoretic Signature Bound".to_string(),
            reason: "Publicly verifiable digital signatures cannot achieve unconditional (information-theoretic) security against an unbounded adversary".to_string(),
        });
    }

    // 5. Public-key cryptography + Unconditional IT impossibility
    if req_closure.contains(&CapTag::PublicKey) && req_closure.contains(&CapTag::UnconditionalIt) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Diffie-Hellman / Impagliazzo-Rudich: Public-Key vs Unconditional Security"
                .to_string(),
            reason: "Public-key primitives cannot be unconditionally (information-theoretically) secure against an unbounded adversary who can invert the public key".to_string(),
        });
    }

    // 6. Shannon's Perfect Secrecy key-length theorem
    if req_closure.contains(&CapTag::PerfectSecrecy)
        && req_closure.contains(&CapTag::KeyShorterThanMsg)
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Shannon (1949): Perfect Secrecy Key-Length Theorem (|K| >= |M|)"
                .to_string(),
            reason: "Perfect secrecy is information-theoretically impossible when the key is shorter than the message (H(K) < H(M))".to_string(),
        });
    }

    // 7. Two-time pad impossibility on Stream OTP
    if req_closure.contains(&CapTag::TwoTimePadSafe) && req_closure.contains(&CapTag::StreamOtp) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Vernam / Shannon OTP Key-Reuse Theorem (Two-Time Pad)".to_string(),
            reason: "Reusing a one-time pad keystream leaks m1 XOR m2; a stream OTP can never be two-time-pad safe".to_string(),
        });
    }

    // 8. Mutually exclusive operational views
    const EXCLUSIVE_VIEWS: &[(ViewTrait, ViewTrait)] = &[
        (ViewTrait::Stateless, ViewTrait::Stateful),
        (ViewTrait::DeterministicApi, ViewTrait::RandomizedApi),
        (ViewTrait::Keyed, ViewTrait::Unkeyed),
        (ViewTrait::Interactive, ViewTrait::NonInteractive),
    ];
    for &(a, b) in EXCLUSIVE_VIEWS {
        if query.required_views.contains(&a) && query.required_views.contains(&b) {
            return Some(ResolveOutcome::Impossible {
                code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
                theorem_ref: "Operational Interface Contradiction".to_string(),
                reason: format!(
                    "Mutually exclusive view traits '{}' and '{}' cannot be satisfied simultaneously",
                    a.label(),
                    b.label()
                ),
            });
        }
    }

    None
}
