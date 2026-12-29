use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};
use std::fmt;

pub const NO_ATTACK_VERDICT_LABEL: &str = "NO ATTACK FOUND WITHIN MODEL";
pub const ATTACK_FOUND_VERDICT_LABEL: &str = "ATTACK FOUND & RE-EXECUTED WITHIN MODEL";
pub const SUSPECTED_FINDING_VERDICT_LABEL: &str =
    "SUSPECTED STATIC FINDING(S) (NOT RE-EXECUTED)";
pub const INCONCLUSIVE_VERDICT_LABEL: &str = "INCONCLUSIVE (BUDGET / EVALUATOR LIMIT)";

/// Cryptographic security goal broken by an attack witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttackGoal {
    KeyRecovery,
    MessageRecovery,
    Distinguisher,
    Forgery,
    SoundnessBreak,
    PolicyViolation,
}

impl fmt::Display for AttackGoal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            AttackGoal::KeyRecovery => "KeyRecovery",
            AttackGoal::MessageRecovery => "MessageRecovery",
            AttackGoal::Distinguisher => "Distinguisher",
            AttackGoal::Forgery => "Forgery",
            AttackGoal::SoundnessBreak => "SoundnessBreak",
            AttackGoal::PolicyViolation => "PolicyViolation",
        };
        f.write_str(s)
    }
}

/// Adversarial oracle/transcript access model required by an attack witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AccessModel {
    CiphertextOnly,
    KnownPlaintext,
    ChosenPlaintext,
    ChosenCiphertext,
    PassiveTranscript,
    ActiveProtocol,
    StaticAudit,
}

impl fmt::Display for AccessModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            AccessModel::CiphertextOnly => "CiphertextOnly",
            AccessModel::KnownPlaintext => "KnownPlaintext",
            AccessModel::ChosenPlaintext => "ChosenPlaintext",
            AccessModel::ChosenCiphertext => "ChosenCiphertext",
            AccessModel::PassiveTranscript => "PassiveTranscript",
            AccessModel::ActiveProtocol => "ActiveProtocol",
            AccessModel::StaticAudit => "StaticAudit",
        };
        f.write_str(s)
    }
}

/// Independently re-executed attack or reduction-counterexample witness.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackWitness {
    pub attack_id: String,
    pub attack_class: String,
    pub target_name: String,
    pub summary: String,
    /// Must be `true` only when the user's actual `.oven` function was executed through
    /// `proofoven-eval` (or exact mathematical falsification) and independently verified on
    /// fresh inputs (Zero False-Positive Contract).
    pub reexecuted_verified: bool,
    pub trace_steps: Vec<String>,
    pub recovered_secret: Option<String>,
    pub observed_advantage: Option<f64>,
    pub claimed_bound: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub goal: Option<AttackGoal>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub access_model: Option<AccessModel>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub queries: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data_bytes: Option<u64>,
    pub repair_recipe: Vec<String>,
    pub diagnostic: DiagnosticEnvelope,
}

fn infer_goal(w: &AttackWitness) -> AttackGoal {
    if let Some(g) = w.goal {
        return g;
    }
    match w.attack_class.as_str() {
        "KeyRecovery" => AttackGoal::KeyRecovery,
        "MessageRecovery" => AttackGoal::MessageRecovery,
        "Distinguisher" => AttackGoal::Distinguisher,
        "Forgery" => AttackGoal::Forgery,
        "ReductionCounterexample" | "SoundnessBreak" | "Replay" => AttackGoal::SoundnessBreak,
        "NonceReuse" => AttackGoal::KeyRecovery,
        _ => AttackGoal::PolicyViolation,
    }
}

fn tokenize_lower(s: &str) -> Vec<&str> {
    s.split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|t| !t.is_empty())
        .collect()
}

fn has_any_token(tokens: &[&str], wanted: &[&str]) -> bool {
    tokens.iter().any(|t| wanted.contains(t))
}

/// Decide whether `w` cryptographically refutes a declared theorem/protocol claim under its
/// threat model and claimed advantage bound.
///
/// Enforces:
/// 1. Advantage dominance: observed advantage must strictly exceed `claimed_bound` (by `> 1e-12`),
///    or exceed `1e-6` when the claim has a symbolic negligible bound (`None`).
/// 2. Goal implication chain: `KeyRecovery => MessageRecovery => Distinguisher` (and
///    `KeyRecovery` also refutes authentication/unforgeability; `Forgery` / `SoundnessBreak`
///    refute unforgeability / soundness / `realizes` claims).
/// 3. Threat-model soundness: e.g. a `ChosenCiphertext` (CCA / SPRP) attack MUST NOT refute a
///    CPA-only / PRP-only / passive / EAV claim (such as 3-round Luby-Rackoff Feistel PRP).
pub fn witness_refutes_claim(
    w: &AttackWitness,
    claim_text: &str,
    threat_text: &str,
    claimed_bound: Option<f64>,
) -> bool {
    // 1. Advantage dominance.
    let obs = w.observed_advantage.unwrap_or(1.0);
    if let Some(bound) = claimed_bound {
        if obs <= bound + 1e-12 {
            return false;
        }
    } else if obs <= 1e-6 {
        return false;
    }

    let claim_low = claim_text.to_lowercase();
    let threat_low = threat_text.to_lowercase();
    let combined = format!("{claim_low} {threat_low}");
    let tokens = tokenize_lower(&combined);

    let has_cca_claim = combined.contains("ind-cca")
        || combined.contains("ind_cca")
        || combined.contains("chosen-ciphertext")
        || combined.contains("chosen_ciphertext")
        || combined.contains("chosen ciphertext")
        || has_any_token(
            &tokens,
            &[
                "cca",
                "cca1",
                "cca2",
                "indcca",
                "indcca1",
                "indcca2",
                "sprp",
                "active",
                "malicious",
                "aead",
            ],
        );

    let has_cpa_claim = has_cca_claim
        || combined.contains("ind-cpa")
        || combined.contains("ind_cpa")
        || combined.contains("chosen-plaintext")
        || combined.contains("chosen_plaintext")
        || combined.contains("chosen plaintext")
        || has_any_token(&tokens, &["cpa", "indcpa", "prp", "prf"]);

    let has_eav_or_passive = combined.contains("ind-eav")
        || combined.contains("ind_eav")
        || combined.contains("ciphertext-only")
        || combined.contains("ciphertext_only")
        || combined.contains("known-plaintext")
        || combined.contains("known_plaintext")
        || combined.contains("semi-honest")
        || combined.contains("honest-but-curious")
        || has_any_token(&tokens, &["eav", "indeav", "passive", "coa", "kpa", "otp"]);

    let is_purely_passive_or_eav = has_eav_or_passive && !has_cpa_claim && !has_cca_claim;

    let has_conf_or_ind_claim = has_cpa_claim
        || has_eav_or_passive
        || combined.contains("~=")
        || combined.contains("===")
        || combined.contains("confidential")
        || combined.contains("secrecy")
        || combined.contains("privacy")
        || combined.contains("indist")
        || has_any_token(&tokens, &["ind", "semantic"]);

    let has_auth_or_proto_claim = combined.contains("realizes")
        || combined.contains("unforge")
        || combined.contains("soundness")
        || combined.contains("int-ctxt")
        || combined.contains("int_ctxt")
        || combined.contains("uf-cma")
        || combined.contains("uf_cma")
        || combined.contains("euf-cma")
        || combined.contains("euf_cma")
        || combined.contains("suf-cma")
        || combined.contains("suf_cma")
        || combined.contains("authenticat")
        || has_any_token(
            &tokens,
            &[
                "euf",
                "suf",
                "cma",
                "auth",
                "sig",
                "signature",
                "mac",
                "forgery",
                "sound",
                "knowledge",
                "zk",
                "zkp",
                "protocol",
                "replay",
                "integrity",
                "aead",
            ],
        );

    let is_generic_claim = claim_low.trim().is_empty()
        || (combined.contains("~=") || combined.contains("==="))
        || (!has_conf_or_ind_claim && !has_auth_or_proto_claim);

    let goal = infer_goal(w);

    // 2. Goal compatibility (with KeyRecovery => MessageRecovery => Distinguisher implication).
    let goal_matches = match goal {
        AttackGoal::PolicyViolation => true,
        AttackGoal::KeyRecovery => {
            // Key recovery breaks confidentiality, IND, PRP/SPRP, and auth/unforgeability alike.
            has_conf_or_ind_claim || has_auth_or_proto_claim || is_generic_claim
        }
        AttackGoal::MessageRecovery | AttackGoal::Distinguisher => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_conf_or_ind_claim || is_generic_claim || combined.contains("realizes")
            }
        }
        AttackGoal::Forgery | AttackGoal::SoundnessBreak => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_auth_or_proto_claim || has_cca_claim || is_generic_claim
            }
        }
    };
    if !goal_matches {
        return false;
    }

    // 3. Threat-model / access-model soundness.
    match w.access_model {
        Some(AccessModel::ChosenCiphertext) => {
            // STRICT: a CCA / SPRP attack ONLY refutes CCA / SPRP / active / malicious claims.
            has_cca_claim
        }
        Some(AccessModel::ChosenPlaintext) => {
            if is_purely_passive_or_eav {
                // KeyRecovery breaks EAV, and a 1-query distinguisher on (m0, m1) IS an IND-EAV
                // distinguisher; multi-query CPA distinguishers do NOT refute purely passive/EAV.
                goal == AttackGoal::KeyRecovery || w.queries == Some(1)
            } else {
                has_cpa_claim
                    || has_conf_or_ind_claim
                    || threat_low.trim().is_empty()
                    || is_generic_claim
                    || (goal == AttackGoal::KeyRecovery && has_auth_or_proto_claim)
            }
        }
        Some(AccessModel::KnownPlaintext) | Some(AccessModel::CiphertextOnly) => {
            // KPA / COA refutes all confidentiality / IND / PRP / SPRP / EAV claims
            // (and KeyRecovery refutes auth/unforgeability too).
            has_conf_or_ind_claim
                || is_generic_claim
                || (goal == AttackGoal::KeyRecovery && has_auth_or_proto_claim)
        }
        Some(AccessModel::ActiveProtocol) | Some(AccessModel::PassiveTranscript) => {
            has_auth_or_proto_claim || is_generic_claim || combined.contains("realizes")
        }
        Some(AccessModel::StaticAudit) | None => true,
    }
}

/// Strict epistemic horizon receipt ensuring bounded falsification never claims "Secure".
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EpistemicHorizonReceipt {
    pub verdict_label: String,
    pub searched_attacks: Vec<String>,
    pub horizon_bounds: String,
    pub unmodeled_classes: Vec<String>,
}

impl EpistemicHorizonReceipt {
    pub fn for_l1(
        has_witness: bool,
        proto_count: usize,
        theorem_count: usize,
        cipher_count: usize,
    ) -> Self {
        Self::for_l1_with_status(
            has_witness,
            false,
            false,
            proto_count,
            theorem_count,
            cipher_count,
        )
    }

    pub fn for_l1_with_status(
        has_verified_witness: bool,
        has_suspected_finding: bool,
        has_inconclusive: bool,
        proto_count: usize,
        theorem_count: usize,
        cipher_count: usize,
    ) -> Self {
        let verdict_label = if has_verified_witness {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else if has_inconclusive {
            INCONCLUSIVE_VERDICT_LABEL.to_string()
        } else if has_suspected_finding {
            SUSPECTED_FINDING_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        };

        Self {
            verdict_label,
            searched_attacks: vec![
                "BRK-19 Caesar / monoalphabetic shift key recovery (proofoven-eval)".to_string(),
                "BRK-20 Repeating-key polyalphabetic / Vigenere 1-query CPA key recovery (proofoven-eval)".to_string(),
                "BRK-21 1-round / 2-round Feistel CPA distinguisher (proofoven-eval)".to_string(),
                "BRK-21-CCA 3-round Feistel Luby-Rackoff CCA distinguisher (proofoven-eval)".to_string(),
                "BRK-ECB Repeated-block 1-query CPA ECB distinguisher (proofoven-eval)".to_string(),
                "BRK-25 Two-time pad / additive-mask reuse executed distinguisher (proofoven-eval)".to_string(),
                "PROTO-REPLAY Multi-round missing replay guard (static AST heuristic)".to_string(),
                "PROTO-MISSING-ZKP Missing dominating zkpVfy check (static AST heuristic)".to_string(),
                "PROTO-FROZEN-HEART Weak Fiat-Shamir transcript binding (static AST heuristic)".to_string(),
                "NONCE-REUSE Duplicate pinned coins / loop-invariant nonce (static AST heuristic)".to_string(),
                "RED-FINITE-TVD Exact-rational finite-domain reduction falsifier".to_string(),
            ],
            horizon_bounds: format!(
                "L1 bounded falsifier: {proto_count} protocol(s) (k <= 2 replay rounds), \
                 {theorem_count} theorem/lemma(s) (finite-domain exact rational TVD), \
                 {cipher_count} cipher/fn target(s) (evaluator-backed classical keys <= 26, Vigenere CPA period=5, Feistel 1r-3r CPA/CCA, 32B ECB)"
            ),
            unmodeled_classes: vec![
                "Unbounded concurrent session interleavings (e.g., ROS / Wagner k-sum)".to_string(),
                "Deep differential/linear/boomerang trails on >= 4-round ciphers (L2/SAT/MILP)"
                    .to_string(),
                "Lattice, number-theoretic & algebraic-geometry attacks (HNP, Coppersmith, Groebner)"
                    .to_string(),
                "Nonlinear invariants and weak-key subspace trails".to_string(),
                "Under-constrained ZK R1CS/PLONKish witness collisions (cvc5 QF_FF)".to_string(),
                "Quantum QROM/O2H attacks and physical side-channel / fault injection".to_string(),
            ],
        }
    }
}

/// Complete output of the L1 falsifier and cryptanalysis engine.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub verdict: OvenVerdict,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
}

/// Build a standardized `DiagnosticEnvelope` tied to a verified `AttackWitness`.
pub fn make_witness_diagnostic(
    code: &str,
    verdict: OvenVerdict,
    span: Span,
    message: String,
    cause: BurnCause,
    attack_id: &str,
    repairs: &[String],
) -> DiagnosticEnvelope {
    let mut diag = DiagnosticEnvelope::error(code, verdict, span, message).with_cause(cause);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in repairs {
        diag = diag.with_repair(tip.clone());
    }
    diag
}
