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
    /// Oracle queries the attack itself needs under `access_model` (its query cost).
    /// Excludes the attacker's offline computation (e.g. trying every key on the known
    /// algorithm) and the fresh re-execution trials used to verify the witness.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub queries: Option<u64>,
    /// Bytes submitted in those `queries`, with the same exclusions.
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

#[derive(Debug, Default)]
struct ClaimProfile {
    ind_eav: bool,
    ind_cpa: bool,
    ind_cca: bool,
    prp: bool,
    prf: bool,
    sprp: bool,
    ow_cpa: bool,
    kem_cpa: bool,
    kem_cca: bool,
    euf_cma: bool,
    int_ctxt: bool,
    aead: bool,
    realizes: bool,
    soundness: bool,
    zk: bool,
    conf_word: bool,
    auth_word: bool,
    equiv_operator: bool,
    raw_empty: bool,
}

impl ClaimProfile {
    fn has_cca_notion(&self) -> bool {
        self.ind_cca || self.sprp || self.kem_cca
    }
    fn has_cpa_notion(&self) -> bool {
        self.ind_cpa || self.prp || self.prf || self.ow_cpa || self.kem_cpa
    }
    fn has_conf(&self) -> bool {
        self.equiv_operator
            || self.conf_word
            || self.ind_eav
            || self.ind_cpa
            || self.ind_cca
            || self.prp
            || self.prf
            || self.sprp
            || self.ow_cpa
            || self.kem_cpa
            || self.kem_cca
            || self.aead
    }
    fn has_auth(&self) -> bool {
        self.realizes
            || self.soundness
            || self.zk
            || self.euf_cma
            || self.int_ctxt
            || self.aead
            || self.auth_word
    }
    fn is_generic(&self) -> bool {
        self.raw_empty || self.equiv_operator || (!self.has_conf() && !self.has_auth())
    }
}

fn parse_claim_profile(claim_text: &str) -> ClaimProfile {
    let mut p = ClaimProfile::default();
    if claim_text.trim().is_empty() {
        p.raw_empty = true;
        return p;
    }
    // Equivalence operators are syntax, not keyword matching.
    p.equiv_operator = claim_text.contains("~=") || claim_text.contains("===") || claim_text.contains("~=_");
    let tokens = proofoven_ir::assumptions::assumption_tokens(claim_text);
    let mut i = 0usize;
    while i < tokens.len() {
        let t = tokens[i].as_str();
        let next = tokens.get(i + 1).map(String::as_str).unwrap_or("");
        let next2 = tokens.get(i + 2).map(String::as_str).unwrap_or("");
        match t {
            "ind" | "indist" => match next {
                "eav" => p.ind_eav = true,
                "cpa" => p.ind_cpa = true,
                "cca" | "cca1" | "cca2" => p.ind_cca = true,
                _ => {}
            },
            "indeav" => p.ind_eav = true,
            "indcpa" => p.ind_cpa = true,
            "indcca" | "indcca1" | "indcca2" => p.ind_cca = true,
            "prp" => p.prp = true,
            "sprp" => p.sprp = true,
            "prf" => p.prf = true,
            "ow" if next == "cpa" => p.ow_cpa = true,
            "kem" if next == "ind" && next2 == "cpa" => p.kem_cpa = true,
            "kem" if next == "ind" && matches!(next2, "cca" | "cca1" | "cca2") => p.kem_cca = true,
            "kemindcpa" => p.kem_cpa = true,
            "kemindcca" | "kemindcca2" => p.kem_cca = true,
            "euf" | "suf" | "uf" if next == "cma" => p.euf_cma = true,
            "eufcma" | "sufcma" | "ufcma" => p.euf_cma = true,
            "int" if next == "ctxt" => p.int_ctxt = true,
            "intctxt" => p.int_ctxt = true,
            "aead" => p.aead = true,
            "realizes" => p.realizes = true,
            "soundness" => p.soundness = true,
            "zk" | "zkp" | "zeroknowledge" => p.zk = true,
            "secrecy" | "privacy" | "confidential" | "confidentiality" | "indistinguishable"
            | "semantic" => p.conf_word = true,
            "unforgeability" | "unforge" | "authenticity" | "authentication" | "integrity"
            | "auth" | "forgery" | "sound" | "knowledge" | "protocol" | "replay" | "sig"
            | "signature" | "mac" | "cma" => p.auth_word = true,
            _ => {}
        }
        i += 1;
    }
    p
}

#[derive(Debug, Default)]
struct ThreatProfile {
    empty: bool,
    invalid: bool,
    semi_honest: bool,
    active: bool,
    chosen_plaintext: bool,
    chosen_ciphertext: bool,
    chosen_message: bool,
    soundness: bool,
}

fn parse_threat_profile(threat_text: &str) -> ThreatProfile {
    let trimmed = threat_text.trim();
    let mut tp = ThreatProfile::default();
    if trimmed.is_empty() {
        tp.empty = true;
        return tp;
    }
    match proofoven_ir::threat::parse_structured_threat(trimmed) {
        Ok(parsed) => {
            use proofoven_ir::threat::ThreatMode;
            for mode in parsed.corruption_modes {
                match mode {
                    ThreatMode::SemiHonest => tp.semi_honest = true,
                    ThreatMode::Malicious
                    | ThreatMode::Byzantine
                    | ThreatMode::Covert
                    | ThreatMode::Mobile => tp.active = true,
                    ThreatMode::ChosenPlaintext => tp.chosen_plaintext = true,
                    ThreatMode::ChosenCiphertext => tp.chosen_ciphertext = true,
                    ThreatMode::ChosenMessage => tp.chosen_message = true,
                    ThreatMode::Soundness => tp.soundness = true,
                    _ => {}
                }
            }
        }
        Err(_) => tp.invalid = true,
    }
    tp
}

/// Structured dominance check on measured advantage vs a claimed bound.
/// Missing advantage is unmeasured (not 1.0); tiny positive bounds are compared directly
/// rather than collapsed into a hardcoded `1e-6` threshold.
fn measured_advantage_dominates(w: &AttackWitness, claimed_bound: Option<f64>) -> bool {
    let Some(obs) = w.observed_advantage else {
        return false;
    };
    if !obs.is_finite() || obs <= 0.0 {
        return false;
    }
    if let Some(bound) = claimed_bound {
        if !bound.is_finite() || bound < 0.0 {
            return false;
        }
        let tol = bound.abs() * 1e-9;
        if obs <= bound + tol {
            return false;
        }
    }
    true
}

/// Decide whether `w` cryptographically refutes a declared theorem/protocol claim under its
/// structured threat model and claimed advantage bound.
///
/// Structured rules:
/// 1. The witness must carry a measured, positive `observed_advantage`; `None` is unmeasured,
///    never treated as 1.0. A concrete bound is compared directly (including tiny bounds);
///    with no numeric bound any positive measured advantage is sufficient.
/// 2. Goals follow `KeyRecovery => MessageRecovery => Distinguisher`, with forgery/soundness
///    goals against authentication/realization claims.
/// 3. Access-model checks use the structured claim notion and the validated threat grammar
///    (`parse_structured_threat`, Spec 14 PRO-01), not keyword substrings. Static audits are
///    never witnesses; an explicitly CCA witness only refutes CCA/SPRP/active-generic claims.
pub fn witness_refutes_claim(
    w: &AttackWitness,
    claim_text: &str,
    threat_text: &str,
    claimed_bound: Option<f64>,
) -> bool {
    if !measured_advantage_dominates(w, claimed_bound) {
        return false;
    }
    if matches!(w.access_model, None | Some(AccessModel::StaticAudit)) {
        return false;
    }

    let claim = parse_claim_profile(claim_text);
    let threat = parse_threat_profile(threat_text);
    if threat.invalid {
        return false;
    }

    let has_cca_notion = claim.has_cca_notion() || claim.aead;
    let has_cpa_claim = has_cca_notion
        || claim.has_cpa_notion()
        || claim.ow_cpa
        || threat.chosen_plaintext;
    let has_eav_or_passive = claim.ind_eav || threat.semi_honest;
    let is_purely_passive_or_eav = has_eav_or_passive && !has_cpa_claim && !has_cca_notion;
    let is_generic_claim = claim.is_generic();
    let has_conf_claim = claim.has_conf();
    let has_auth_claim = claim.has_auth();
    let has_cca_claim = has_cca_notion
        || (is_generic_claim && (threat.chosen_ciphertext || threat.active));
    let passive_only_threat = threat.semi_honest
        && !threat.active
        && !threat.chosen_plaintext
        && !threat.chosen_ciphertext;

    let goal = infer_goal(w);
    let goal_matches = match goal {
        AttackGoal::PolicyViolation => true,
        AttackGoal::KeyRecovery => has_conf_claim || has_auth_claim || is_generic_claim,
        AttackGoal::MessageRecovery | AttackGoal::Distinguisher => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_conf_claim || is_generic_claim || claim.realizes
            }
        }
        AttackGoal::Forgery | AttackGoal::SoundnessBreak => {
            if w.attack_class == "ReductionCounterexample" {
                true
            } else {
                has_auth_claim || has_cca_claim || is_generic_claim
            }
        }
    };
    if !goal_matches {
        return false;
    }

    match w.access_model {
        Some(AccessModel::ChosenCiphertext) => has_cca_claim && !passive_only_threat,
        Some(AccessModel::ChosenPlaintext) => {
            if is_purely_passive_or_eav {
                // Key recovery breaks EAV, and a 1-query distinguisher IS an EAV
                // distinguisher; multi-query CPA distinguishers do not refute passive/EAV.
                goal == AttackGoal::KeyRecovery || w.queries == Some(1)
            } else {
                has_cpa_claim
                    || has_conf_claim
                    || threat.empty
                    || is_generic_claim
                    || (goal == AttackGoal::KeyRecovery && has_auth_claim)
            }
        }
        Some(AccessModel::KnownPlaintext) | Some(AccessModel::CiphertextOnly) => {
            has_conf_claim
                || is_generic_claim
                || (goal == AttackGoal::KeyRecovery && has_auth_claim)
        }
        Some(AccessModel::ActiveProtocol) | Some(AccessModel::PassiveTranscript) => {
            has_auth_claim || is_generic_claim || claim.realizes
        }
        Some(AccessModel::StaticAudit) | None => false,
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
